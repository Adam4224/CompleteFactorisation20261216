module

public import BitYPublicPrefix

@[expose] public section

noncomputable section
namespace BitYPublic
open BitXCode BitYCost BitYFeasible BitYMetadata
open BitYProbeCount (lambdas)
open BitYPre (indexed)
open BitXCode (index)
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
namespace Floor
open BitPrivateStripFloorPrice (natural signed along prefixMeter)
open EuclideanFloorSum (swaps linear)
variable {S : Type} {e : S → T} {w f g : S → ℕ}
open BitYDigit (divide)
open BitYRatio (positive)
open PhysicalStripFibres (low high)
open PhysicalStripPrefix (ceilDiv start)
variable {h m a c q M V Q r s b z : S → ℕ}
namespace Rank
structure Input where
  q : ℕ
  M : ℕ
  V : ℕ
  Q : ℕ
  r : ℕ
  s : ℕ
  h : ℕ

def input (x : Input) := T.pair (num x.q) (.pair (num x.M) (.pair (num x.V) (.pair (num x.Q) (.pair (num x.r) (.pair (num x.s) (num x.h))))))
def size (x : Input) := x.q.size+x.M.size+x.V.size+x.Q.size+x.r.size+x.s.size+x.h.size
theorem arg_q : Num input size Input.q :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.left⟩
theorem arg_M : Num input size Input.M :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.right.left⟩
theorem arg_V : Num input size Input.V :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.right.right.left⟩
theorem arg_Q : Num input size Input.Q :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.right.right.right.left⟩
theorem arg_r : Num input size Input.r :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.right.right.right.right.left⟩
theorem arg_s : Num input size Input.s :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.right.right.right.right.right.left⟩
theorem arg_h : Num input size Input.h :=
  ⟨Small.scale.mono (by intro x; unfold size; omega),Fast.input.right.right.right.right.right.right⟩

def encode (z : ℕ × ℕ) := T.pair (num z.1) (num z.2)
def pos (x : Input) := prefixMeter x.q x.M x.V x.Q x.r x.s x.h
theorem fast : Fast input size (fun x => encode (pos x)) := by
  have h := prefix_fast arg_q arg_M arg_V arg_Q arg_r arg_s arg_h
  exact h.1.fast.pair h.2.fast

def core {out : Input → T} (h' : Fast input size out) := Classical.choose h'
def exponent {out : Input → T} (h' : Fast input size out) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec h')).1
def body {out : Input → T} (h' : Fast input size out) :=
  T.app (.lam (core h')) (.mk (index 6) (.mk (index 5) (.mk (index 4)
    (.mk (index 3) (.mk (index 2) (.mk (index 1) .arg))))))
def code {out : Input → T} (h' : Fast input size out) := lambdas 7 (body h')
def price {out : Input → T} (h' : Fast input size out) (x : Input) :=
  (size x+2)^exponent h'+80

abbrev Fn (α : Type) := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α
abbrev Rule {α : Type} (R : Rel α) :=
  Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ =>
  Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ => R

theorem body_ok {out : Input → T} (h' : Fast input size out) (q M V Q r s h : ℕ) (ρ : T) :
    Within (body h') (BitYProbeCount.frame (num h) (lambdas 0 (body h')) (BitYProbeCount.frame (num s) (lambdas 1 (body h')) (BitYProbeCount.frame (num r) (lambdas 2 (body h')) (BitYProbeCount.frame (num Q) (lambdas 3 (body h')) (BitYProbeCount.frame (num V) (lambdas 4 (body h')) (BitYProbeCount.frame (num M) (lambdas 5 (body h')) (BitYProbeCount.frame (num q) (lambdas 6 (body h')) ρ)))))))
      (out ⟨q,M,V,Q,r,s,h⟩) ((size ⟨q,M,V,Q,r,s,h⟩+2)^exponent h'+66) := by
  let t : Input := ⟨q,M,V,Q,r,s,h⟩
  have l := Classical.choose_spec (Classical.choose_spec h')
  have e : ∀ c, Within (core h') (.pair (input t) c) (out t) ((size t+2)^exponent h') :=
    fun c => (l.2 t c).mono (Classical.choose_spec l.1 t)
  exact (Within.app .lam ((indexed 6 rfl).mk ((indexed 5 rfl).mk ((indexed 4 rfl).mk ((indexed 3 rfl).mk ((indexed 2 rfl).mk ((indexed 1 rfl).mk Within.arg)))))) (e _)).mono (by unfold t; omega)

theorem counted {out : Input → T} (h' : Fast input size out)
    {a0 a1 a2 a3 a4 a5 a6 ρ : T} {i0 i1 i2 i3 i4 i5 i6 q M V Q r s h : ℕ}
    (h0 : Within a0 ρ (num q) i0)
    (h1 : Within a1 ρ (num M) i1)
    (h2 : Within a2 ρ (num V) i2)
    (h3 : Within a3 ρ (num Q) i3)
    (h4 : Within a4 ρ (num r) i4)
    (h5 : Within a5 ρ (num s) i5)
    (h6 : Within a6 ρ (num h) i6) :
    Within (.app (.app (.app (.app (.app (.app (.app (code h') a0) a1) a2) a3) a4) a5) a6) ρ
      (out ⟨q,M,V,Q,r,s,h⟩) (i0+i1+i2+i3+i4+i5+i6+price h' ⟨q,M,V,Q,r,s,h⟩) := by
  have ev := body_ok h' q M V Q r s h ρ
  exact (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app (Within.app .lam h0 .lam) h1 .lam) h2 .lam) h3 .lam) h4 .lam) h5 .lam) h6 ev).mono (by unfold price; omega)

theorem realizes {α : Type} {R : Rel α} (f : Fn α) {out : Input → T}
    (h' : Fast input size out) (rel : ∀ x : Input, R (f x.q x.M x.V x.Q x.r x.s x.h) (out x))
    (ρ : T) : Realizes (Rule R) f (code h') ρ := by
  apply Realizes.lam
  rintro q _ rfl
  apply Realizes.lam
  rintro M _ rfl
  apply Realizes.lam
  rintro V _ rfl
  apply Realizes.lam
  rintro Q _ rfl
  apply Realizes.lam
  rintro r _ rfl
  apply Realizes.lam
  rintro s _ rfl
  apply Realizes.lam
  rintro h _ rfl
  exact ⟨_,(body_ok h' q M V Q r s h ρ).value,rel ⟨q,M,V,Q,r,s,h⟩⟩

end Rank
end Floor
end BitYPublic
#print axioms BitYPublic.Floor.Rank.fast
