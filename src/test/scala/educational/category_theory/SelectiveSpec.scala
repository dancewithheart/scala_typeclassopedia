package educational.category_theory

import educational.abstract_algebra.{Monoid, MonoidInstances}
import educational.category_theory.SelectiveInstances._
import educational.data.Const
import org.scalatest.funspec.AnyFunSpec
import org.scalatest.matchers.must.Matchers

class SelectiveSpec extends AnyFunSpec with Matchers {

  type Log = List[String]
  type Logged[A] = (Log, A)
  type Effects[A] = Const[Log, A]

  implicit val logMonoid: Monoid[Log] =
    MonoidInstances.createMonoid[Log](Nil, _ ++ _)

  val loggedMonad: Monad[Logged] = new Monad[Logged] {
    def pure[A](value: A): Logged[A] = (Nil, value)
    def flatMap[A, B](ma: Logged[A])(f: A => Logged[B]): Logged[B] = {
      val (log, b) = f(ma._2)
      (ma._1 ++ log, b)
    }
  }

  val runNeeded: Selective[Logged] = fromMonad(loggedMonad)
  val runAll: Selective[Logged] = fromApplicative(loggedMonad)

  def logged[A](name: String, value: A): Logged[A] = (List(name), value)
  def effect[A](name: String): Effects[A] = Const(List(name))

  /** The laws are stated inside an instance, so delegate to the tested one. */
  class LawsOf[F[_]](S: Selective[F]) extends SelectiveLaws[F] {
    def pure[A](value: A): F[A] = S.pure(value)
    def ap[A, B](ff: F[A => B])(fa: F[A]): F[B] = S.ap(ff)(fa)
    override def map[A, B](fa: F[A])(f: A => B): F[B] = S.map(fa)(f)
    def select[A, B](fab: F[Either[A, B]], ff: F[A => B]): F[B] =
      S.select(fab, ff)
  }

  def checkLaws[F[_]](S: Selective[F])(samples: List[F[Unit]]): Unit = {
    val laws = new LawsOf[F](S)
    def all[A](values: A*): List[F[A]] =
      for { s <- samples; a <- values.toList } yield S.map(s)(_ => a)

    val inc: Int => Int = _ + 1
    val times7: Int => Int = _ * 7
    val eithers = List[Either[Int, Int]](Left(1), Right(2))

    it("identity") {
      all(eithers: _*).foreach(x => assert(laws.selectIdentity(x)))
    }
    it("distributivity") {
      for { x <- eithers; y <- all(inc); z <- all(times7) }
        assert(laws.selectDistributivity(x, y, z))
    }
    it("associativity") {
      val g: String => Int => Int = c => a => c.length * 100 + a
      for {
        x <- all(eithers: _*)
        y <- all[Either[String, Int => Int]](Left("abc"), Right(inc))
        z <- all(g)
      } assert(laws.selectAssociativity(x, y, z))
    }
    it("select expressed by branch") {
      for { x <- all(eithers: _*); f <- all(inc) }
        S.branch(x, f, S.pure(identity[Int] _)) mustBe S.select(x, f)
    }
    it("applicative laws") {
      assert(laws.homomorphismLaw(inc, 1))
      all(inc).foreach(f => assert(laws.interchangeLaw(f, 1)))
      all(1).foreach { fa =>
        assert(laws.apIdentityLaw(fa))
        assert(laws.mapLikeDerivedLaw(inc, fa))
      }
    }
  }

  val loggedSamples: List[Logged[Unit]] =
    List(logged("a", ()), logged("b", ()), (Nil, ()))
  val effectSamples: List[Effects[Unit]] =
    List(effect("a"), effect("b"), Const(Nil))

  describe("laws of fromMonad for Option") {
    checkLaws(fromMonad(MonadInstance.optionMonad))(List(Some(()), None))
  }
  describe("laws of fromApplicative for Option") {
    checkLaws(fromApplicative(MonadInstance.optionMonad))(List(Some(()), None))
  }
  describe("laws of fromMonad for Logged") {
    checkLaws(runNeeded)(loggedSamples)
  }
  describe("laws of fromApplicative for Logged") {
    checkLaws(runAll)(loggedSamples)
  }
  describe("laws of over") {
    checkLaws[Effects](over[Log])(effectSamples)
  }
  describe("laws of under") {
    checkLaws[Effects](under[Log])(effectSamples)
  }

  describe("select") {
    val left: Logged[Either[Int, String]] = logged("x", Left(1))
    val right: Logged[Either[Int, String]] = logged("x", Right("one"))
    val f: Logged[Int => String] = logged("f", _.toString)

    it("fromMonad runs the function effect only for Left") {
      runNeeded.select(left, f) mustBe ((List("x", "f"), "1"))
      runNeeded.select(right, f) mustBe ((List("x"), "one"))
    }

    it("fromApplicative always runs the function effect") {
      runAll.select(left, f) mustBe ((List("x", "f"), "1"))
      runAll.select(right, f) mustBe ((List("x", "f"), "one"))
    }

    it("the laws do not decide what happens for a pure value") {
      val pureLeft = under[Log].pure[Either[Int, String]](Left(1))
      val pureRight = over[Log].pure[Either[Int, String]](Right("one"))
      under[Log].select(pureLeft, effect[Int => String]("f")) mustBe Const(Nil)
      over[Log].select(pureRight, effect[Int => String]("f")) mustBe
        Const(List("f"))
    }
  }

  describe("branch") {
    it("fromMonad runs only the chosen effect") {
      def run(x: Either[Int, String]): Logged[Int] =
        runNeeded.branch[Int, String, Int](
          logged("x", x),
          logged("left", _ + 1),
          logged("right", _.length)
        )
      run(Left(1)) mustBe ((List("x", "left"), 2))
      run(Right("abc")) mustBe ((List("x", "right"), 3))
    }
  }

  describe("one program, run and analysed") {
    // a build step: use the cached result or compile
    def build[F[_]](F: Selective[F])(
        isCached: F[Boolean],
        download: F[String],
        compile: F[String]
    ): F[String] = F.ifS(isCached)(download, compile)

    def analyse(S: Selective[Effects]): Log =
      build[Effects](S)(effect("check"), effect("download"), effect("compile")).a

    def run(cached: Boolean): Logged[String] =
      build(runNeeded)(
        logged("check", cached),
        logged("download", "from cache"),
        logged("compile", "compiled")
      )

    it("runs one of the two effects") {
      run(cached = true) mustBe ((List("check", "download"), "from cache"))
      run(cached = false) mustBe ((List("check", "compile"), "compiled"))
    }
    it("over lists effects that may run, under those that always run") {
      analyse(over[Log]) mustBe List("check", "download", "compile")
      analyse(under[Log]) mustBe List("check")
    }
  }

  describe("whenS") {
    it("runs the effect only if the condition holds") {
      def run(cond: Boolean): Log =
        runNeeded.whenS(logged("cond", cond))(logged("action", ()))._1
      run(true) mustBe List("cond", "action")
      run(false) mustBe List("cond")
    }
  }

  describe("apS") {
    it("equals ap for a Monad") {
      val f: Logged[Int => Int] = logged("f", _ + 1)
      val a = logged("a", 1)
      runNeeded.apS(f)(a) mustBe runNeeded.ap(f)(a)
    }
    it("differs from ap for under") {
      val f = effect[Int => Int]("f")
      val a = effect[Int]("a")
      under[Log].ap(f)(a) mustBe Const(List("f", "a"))
      under[Log].apS(f)(a) mustBe Const(List("f"))
    }
  }
}
