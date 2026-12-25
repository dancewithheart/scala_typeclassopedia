package educational.category_theory

import educational.abstract_algebra.Monoid
import educational.data.Const

/** Selective Applicative Functors
  *
  * select has the shape of a monoid multiplication for the following product,
  * but :|: is not a monoidal tensor: nested select can be regrouped to the
  * left, but not always to the right.
  *
  * data (:|:) f g a where
  * (:|:) :: f (Either x a) -> g (x -> a) -> (:|:) f g a
  *
  * functor products which correspond to Applicative and Monad:
  *
  * data (:+:) f g a where
  * (:+:) :: f x -> g (x -> a) -> (f :+: g) a
  *
  * data (:*:) f g a where
  * (:*:) :: f x -> (x -> g a) -> (:*:) f g a
  *
  * Applicative/Selective/Monad could be written as follows:
  *
  * class Applicative f where
  * pure :: Identity ~> f
  * (<*>) :: f :+: f ~> f
  *
  * class Selective f where
  * pure :: Identity ~> f
  * (<*?) :: f :|: f ~> f
  *
  * class Monad f where
  * return :: Identity ~> f
  * join :: f :*: f ~> f
  *
  * @see [[https://blogs.ncl.ac.uk/andreymokhov/selective/ Andrey Mokhov Selective applicative functors]]
  * @see [[https://github.com/snowleopard/selective Haskell library]]
  * @see [[https://blog.veritates.love/selective_applicatives_theoretical_basis.html MonoidMusician Selective Applicative Functors, theoretical basis]]
  */
trait Selective[F[_]] extends Applicative[F] {

  /**
    * Apply the function A => B to the value in Left. For Right the function is
    * not needed, and an instance may skip its effect.
    */
  def select[A, B](fab: F[Either[A, B]], ff: F[A => B]): F[B]

  // derived methods

  /** Apply fac to the value in Left or fbc to the value in Right. */
  def branch[A, B, C](
      fab: F[Either[A, B]],
      fac: F[A => C],
      fbc: F[B => C]
  ): F[C] = {
    val x: F[Either[A, Either[B, C]]] = map(fab)(_.map(b => Left(b)))
    val y: F[A => Either[B, C]] = map(fac)(f => a => Right(f(a)))
    select(select(x, y), fbc)
  }

  /** Choose one of two effects. */
  def ifS[A](cond: F[Boolean])(ifTrue: F[A], ifFalse: F[A]): F[A] = {
    val choice: F[Either[Unit, Unit]] =
      map(cond)(c => if (c) Left(()) else Right(()))
    branch[Unit, Unit, A](
      choice,
      map(ifTrue)(a => _ => a),
      map(ifFalse)(a => _ => a)
    )
  }

  /** Run the effect only if the condition holds. */
  def whenS(cond: F[Boolean])(fa: F[Unit]): F[Unit] =
    ifS(cond)(fa, pure(()))

  /**
    * Applicative ap expressed by select. It equals ap for every Monad, but not
    * for every Selective: see under.
    *
    * It can not be the default implementation of ap, because it uses map, and
    * Applicative defines map using ap.
    */
  def apS[A, B](ff: F[A => B])(fa: F[A]): F[B] =
    select[A => B, B](map(ff)(f => Left(f)), map(fa)(a => f => f(a)))
}

object SelectiveInstances {

  /** Every Applicative is Selective: always run both effects. */
  def fromApplicative[F[_]](AF: Applicative[F]): Selective[F] =
    new Selective[F] {
      def pure[A](value: A): F[A] = AF.pure(value)
      def ap[A, B](ff: F[A => B])(fa: F[A]): F[B] = AF.ap(ff)(fa)
      override def map[A, B](fa: F[A])(f: A => B): F[B] = AF.map(fa)(f)

      def select[A, B](fab: F[Either[A, B]], ff: F[A => B]): F[B] =
        AF.liftA2[Either[A, B], A => B, B]((ab, f) => ab.fold(f, identity))(
          fab,
          ff
        )
    }

  /** Every Monad is Selective: run the second effect only for Left. */
  def fromMonad[F[_]](MF: Monad[F]): Selective[F] =
    new Selective[F] {
      def pure[A](value: A): F[A] = MF.pure(value)
      def ap[A, B](ff: F[A => B])(fa: F[A]): F[B] = MF.ap(ff)(fa)
      override def map[A, B](fa: F[A])(f: A => B): F[B] = MF.map(fa)(f)

      def select[A, B](fab: F[Either[A, B]], ff: F[A => B]): F[B] =
        MF.flatMap(fab) {
          case Left(a)  => MF.map(ff)(f => f(a))
          case Right(b) => MF.pure(b)
        }
    }

  /** Static analysis: collect all effects that may run. */
  def over[M](implicit M: Monoid[M]): Selective[Const[M, *]] =
    fromApplicative[Const[M, *]](constApplicative[M])

  /** Static analysis: collect only effects that run in every case. */
  def under[M](implicit M: Monoid[M]): Selective[Const[M, *]] =
    new Selective[Const[M, *]] {
      private val AF: Applicative[Const[M, *]] = constApplicative[M]

      def pure[A](value: A): Const[M, A] = AF.pure(value)
      def ap[A, B](ff: Const[M, A => B])(fa: Const[M, A]): Const[M, B] =
        AF.ap(ff)(fa)

      def select[A, B](
          fab: Const[M, Either[A, B]],
          ff: Const[M, A => B]
      ): Const[M, B] = Const(fab.a)
    }

  private def constApplicative[M](implicit
      M: Monoid[M]
  ): Applicative[Const[M, *]] =
    new Applicative[Const[M, *]] {
      def pure[A](value: A): Const[M, A] = Const(M.empty)
      def ap[A, B](ff: Const[M, A => B])(fa: Const[M, A]): Const[M, B] =
        Const(M.combine(ff.a, fa.a))
    }
}

trait SelectiveLaws[F[_]] extends ApplicativeLaws[F] with Selective[F] {

  // select(x, pure(identity)) == map(x)(_.merge)
  def selectIdentity[A](x: F[Either[A, A]]): Boolean = {
    val l: F[A] = select(x, pure(identity[A] _))
    val r: F[A] = map(x)(_.merge)
    l == r
  }

  // select(pure(x), y *> z) == select(pure(x), y) *> select(pure(x), z)
  def selectDistributivity[A, B](
      x: Either[A, B],
      y: F[A => B],
      z: F[A => B]
  ): Boolean = {
    val l: F[B] = select(pure(x), productR(y, z))
    val r: F[B] = productR(select(pure(x), y), select(pure(x), z))
    l == r
  }

  // select(x, select(y, z)) == select(select(x1, y1), z1)
  def selectAssociativity[A, B, C](
      x: F[Either[A, B]],
      y: F[Either[C, A => B]],
      z: F[C => A => B]
  ): Boolean = {
    val l: F[B] = select(x, select(y, z))

    val x1: F[Either[A, Either[(C, A), B]]] = map(x)(_.map(b => Right(b)))
    val y1: F[A => Either[(C, A), B]] =
      map(y)(cf => a => cf.fold(c => Left((c, a)), f => Right(f(a))))
    val z1: F[((C, A)) => B] = map(z)(g => { case (c, a) => g(c)(a) })
    val r: F[B] = select(select(x1, y1), z1)

    l == r
  }

  // run both effects and keep the second result: fa *> fb
  private def productR[A, B](fa: F[A], fb: F[B]): F[B] =
    liftA2[A, B, B]((_, b) => b)(fa, fb)
}
