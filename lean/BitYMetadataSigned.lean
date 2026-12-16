module

public import BitYBird
public import BitYFeasibleRec

@[expose] public section

/-! Polynomial closure for signed computations on the tree evaluator. -/
namespace BitYMetadata
open BitXCode BitYCost BitYFeasible
variable {S U : Type} {w f g : S → ℕ} {e : S → T} {e' : U → T} {a b : S → ℤ}

structure Signed (e : S → T) (w : S → ℕ) (a : S → ℤ) : Prop where
  width : Small w (fun s => (a s).natAbs.size)
  fast : Fast e w (fun s => integer (a s))

theorem Signed.const (n : ℤ) : Signed e w (fun _ => n) := ⟨.const _,.const _⟩

theorem Signed.eq (h : Signed e w a) (eq : ∀ s, a s = b s) : Signed e w b := funext eq ▸ h

theorem Signed.bind (h : Signed e w a) (r : U → S)
    (q : Fast e' (fun u => w (r u)) (fun u => e (r u))) :
    Signed e' (fun u => w (r u)) (fun u => a (r u)) :=
  ⟨h.width.pull r,Fast.bind r q h.fast⟩

theorem Signed.abs (h : Signed e w a) : Num e w (fun s => (a s).natAbs) := by
  refine ⟨h.width,?_⟩
  obtain ⟨p,_,hp,ep⟩ := h.fast
  refine ⟨.app absCode p,_,(hp.add ((Small.const 15).mul h.width)).add (.const 15),?_⟩
  intro s c
  obtain ⟨_,le,ec⟩ := ep s c
  exact Within.mono (BitYArithmetic.abs_counted ec) (by omega)

theorem cast (h : Num e w f) : Signed e w (fun s => (f s:ℤ)) := by
  refine ⟨h.width,?_⟩
  exact (Fast.const (.bit false)).pair h.fast

theorem Signed.add (ha : Signed e w a) (hb : Signed e w b) :
    Signed e w (fun s => a s + b s) := by
  refine ⟨((ha.width.max hb.width).add (.const 1)).mono (fun s => BitYBird.int_size_add _ _),?_⟩
  obtain ⟨p,_,hp,ep⟩ := ha.fast
  obtain ⟨q,_,hq,eq⟩ := hb.fast
  have fee := ((Small.const 121).mul (ha.width.add hb.width)).add (.const 125)
  refine ⟨.app (.app intAddCode p) q,_,(hp.add hq).add fee,?_⟩
  intro s c
  obtain ⟨_,h1,e1⟩ := ep s c
  obtain ⟨_,h2,e2⟩ := eq s c
  exact Within.mono (BitYArithmetic.intAdd_counted e1 e2) (by omega)

theorem Signed.sub (ha : Signed e w a) (hb : Signed e w b) :
    Signed e w (fun s => a s - b s) := by
  refine ⟨((ha.width.max hb.width).add (.const 1)).mono (fun s => ?_),?_⟩
  · rw [sub_eq_add_neg]
    simpa only [Int.natAbs_neg] using BitYBird.int_size_add (a s) (-b s)
  obtain ⟨p,_,hp,ep⟩ := ha.fast
  obtain ⟨q,_,hq,eq⟩ := hb.fast
  have fee := ((Small.const 136).mul (ha.width.add hb.width)).add (.const 168)
  refine ⟨.app (.app intSubCode p) q,_,(hp.add hq).add fee,?_⟩
  intro s c
  obtain ⟨_,h1,e1⟩ := ep s c
  obtain ⟨_,h2,e2⟩ := eq s c
  exact Within.mono (BitYArithmetic.intSub_counted e1 e2) (by omega)

theorem Signed.mul (ha : Signed e w a) (hb : Signed e w b) :
    Signed e w (fun s => a s * b s) := by
  refine ⟨(ha.width.add hb.width).mono (fun s => BitYBird.int_size_mul _ _),?_⟩
  obtain ⟨p,_,hp,ep⟩ := ha.fast
  obtain ⟨q,_,hq,eq⟩ := hb.fast
  have fee : Small w (fun s => BitYArithmetic.intMulCost (a s).natAbs.size (b s).natAbs.size) :=
    ((ha.width.mul (((Small.const 64).mul hb.width).add (.const 60))).add
      ((Small.const 30).mul (ha.width.add hb.width))).add (.const 96)
  refine ⟨.app (.app intMulCode p) q,_,(hp.add hq).add fee,?_⟩
  intro s c
  obtain ⟨_,h1,e1⟩ := ep s c
  obtain ⟨_,h2,e2⟩ := eq s c
  exact Within.mono (BitYArithmetic.intMul_counted e1 e2) (by omega)

theorem Signed.branch (x : Num e w f) (y : Num e w g) (ha : Signed e w a) (hb : Signed e w b) :
    Signed e w (fun s => if f s ≤ g s then a s else b s) := by
  refine ⟨(ha.width.max hb.width).mono (fun s => by split <;> omega),?_⟩
  obtain ⟨p,_,hp,ex⟩ := x.fast
  obtain ⟨q,_,hq,ey⟩ := y.fast
  obtain ⟨u,_,hu,eu⟩ := ha.fast
  obtain ⟨v,_,hv,ev⟩ := hb.fast
  have fee := ((hp.add hq).add ((Small.const 38).mul x.width)).add (.const 37)
  refine ⟨.branch (.app (.app leCode p) q) v u,_,(fee.add (hu.max hv)).add (.const 1),?_⟩
  intro s c
  obtain ⟨_,h1,e1⟩ := ex s c
  obtain ⟨_,h2,e2⟩ := ey s c
  obtain ⟨_,le,ec⟩ := BitYArithmetic.le_counted e1 e2
  dsimp only
  by_cases h : f s ≤ g s
  · rw [ite_eq_left h]
    rw [decide_eq_true h] at ec
    exact (Within.yes (exact_cost ec) (eu s c)).mono (by omega)
  · rw [ite_eq_right h]
    rw [decide_eq_false h] at ec
    exact (Within.no (exact_cost ec) (ev s c)).mono (by omega)

theorem Signed.ifeq (x : Num e w f) (y : Num e w g) (ha : Signed e w a) (hb : Signed e w b) :
    Signed e w (fun s => if f s = g s then a s else b s) :=
  (Signed.branch x y (Signed.branch y x ha hb) hb).eq (by
    intro s
    split <;> split <;> first | rfl | omega)

theorem Signed.pow (ha : Signed e w a) (len : Num e w f) (count : Small w f) :
    Signed e w (fun s => a s ^ f s) := by
  let x (s : S) (i : ℕ) := integer (a s ^ i)
  have bound := (count.mul ha.width).add (.const 1)
  have lim (s : S) (i : ℕ) (hi : i ≤ f s) :
      (a s ^ i).natAbs.size ≤ f s*(a s).natAbs.size + 1 := by
    rw [Int.natAbs_pow]
    exact (BitYArithmetic.size_pow _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) 1)
  refine ⟨bound.mono (fun s => lim s _ le_rfl),Fast.iterate (x:=x) len count ?_ ?_⟩
  · simpa only [x,pow_zero] using (Fast.const (e:=e) (w:=w) (integer 1))
  · have prev : Signed (inputs e f x) (fun u => w u.1) (fun u => a u.1 ^ u.2.val) :=
      ⟨(bound.pull (fun u : Index f => u.1)).mono (fun u => lim _ _ u.2.isLt.le),state _ _ _ _⟩
    have next := prev.mul (ha.bind (fun u : Index f => u.1) (base _ _ _ _))
    simpa only [x,pow_succ] using next.fast

end BitYMetadata

set_option linter.hashCommand false in
#print axioms BitYMetadata.Signed.pow
