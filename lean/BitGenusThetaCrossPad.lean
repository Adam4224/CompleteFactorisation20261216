module

public import BitGenusThetaCopies
public import BitGenusThetaZeroTransport

@[expose] public section

/-! A common residual pair for two decompositions of one sum. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)
variable (z w : T.S)

def ClearAt (a : G) := T.Free a ∧ ¬T.Hit a z ∧ ¬T.Hit a w

def CleanAt (a b : G) := T.ClearAt z w a ∧ T.ClearAt z w b ∧ T.Apart a b ∧ T.Apart a (-b) ∧
  T.ClearAt z w (-(a+b))

theorem typical_clear : T.Typical (T.ClearAt z w) :=
  T.typical_free.both ((T.typical_miss z).both (T.typical_miss w))

theorem typical_clean_at {a : G} (h : T.ClearAt z w a) :
    T.Typical (T.CleanAt z w a) := by
  have p := T.typical_clear z w
  have k := T.typical_apart h.1.1
  exact (p.both (k.both (k.negate.both (p.negate.shift a)))).mono fun _ c => ⟨h,c⟩

variable {T z w}
theorem ClearAt.off {a : G} (h : T.ClearAt z w a) :
    z.val ∉ T.axis a ∧ w.val ∉ T.axis a :=
  ⟨mt (T.hit_axis h.1.1 z).mp h.2.1,mt (T.hit_axis h.1.1 w).mp h.2.2⟩

structure Anchor (T : Theta G) (z w : T.S) (a b c d : G) : Prop where
  clean : T.CleanAt z w a b
  clear : z.val ∉ T.axis c ∧ z.val ∉ T.axis d ∧ w.val ∉ T.axis c ∧ w.val ∉ T.axis d
  fiber : ∃ t : T.S, T.Miss a t ∧ T.Miss b t ∧ T.flip t ≠ t ∧
    ∀ u, T.orbit t u → u.val ∈ T.axis c ∨ u.val ∈ T.axis d

theorem common_pad (fin : {t | T.flip t = t}.Finite) {a b p q : G}
    (h : T.CleanAt z w a b) (k : T.CleanAt z w p q) :
    ∃ c d, a+b+c+d = 0 ∧ T.Anchor z w a b c d ∧ T.Anchor z w p q c d := by
  have r := h.2.2.2.2
  have avoid := ((((((fin.union (T.miss_finite h.1.1.1)).union (T.miss_finite h.2.1.1.1)).union
    (T.miss_finite k.1.1.1)).union (T.miss_finite k.2.1.1.1)).union (T.miss_finite r.1.1)).union
    (show ({z,T.flip z,w,T.flip w} : Set T.S).Finite by simp))
  let : Infinite T.S := T.infinite.to_subtype
  obtain ⟨t,_,nt⟩ := Set.infinite_univ.exists_notMem_finite avoid
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,Set.mem_insert_iff,
    Set.mem_singleton_iff] at nt
  obtain ⟨⟨⟨⟨⟨⟨nf,ma⟩,mb⟩,mp⟩,mq⟩,mm⟩,tz,tfz,tw,tfw⟩ := nt
  obtain ⟨⟨x,y⟩,e⟩ := T.onto (-(a+b))
  have bal : a+b+T.sum (x,t)+T.sum (y,T.flip t) = 0 := by
    rw [add_assoc _ (T.sum (x,t)),show T.sum (x,t)+T.sum (y,T.flip t) = T.sum (x,y) by
      simp only [sum,flip];abel,e,add_neg_cancel]
  rw [← e] at mm r
  have nx : t ≠ T.flip x := fun f => mm.2 (by rw [f,T.flip_flip];exact T.hit_left ..)
  have ny : T.flip t ≠ T.flip y := fun f => mm.1
    (by rw [T.flip_flip.injective f];exact T.hit_right ..)
  have ex (u : T.S) : u.val ∈ T.axis (T.sum (x,t)) ↔ u = x ∨ u = t := T.minus_secant x t u nx
  have ey (u : T.S) : u.val ∈ T.axis (T.sum (y,T.flip t)) ↔ u = y ∨ u = T.flip t := T.minus_secant y (T.flip t) u ny
  have off (u : T.S) (nu : ¬T.Hit (T.sum (x,y)) u) (v : t ≠ u) (v' : t ≠ T.flip u) :
      u.val ∉ T.axis (T.sum (x,t)) ∧ u.val ∉ T.axis (T.sum (y,T.flip t)) := by
    rw [ex,ey]
    exact ⟨fun s => s.elim (fun e => nu (e.symm ▸ T.hit_left x y)) (Ne.symm v),
      fun s => s.elim (fun e => nu (e.symm ▸ T.hit_right x y))
        (fun e => v' (by rw [e,T.flip_flip]))⟩
  have both (u) (m : T.orbit t u) :
      u.val ∈ T.axis (T.sum (x,t)) ∨ u.val ∈ T.axis (T.sum (y,T.flip t)) := by
    rw [ex,ey]
    exact m.imp Or.inr Or.inr
  obtain ⟨u,v⟩ := off z r.2.1 tz tfz
  obtain ⟨s,l⟩ := off w r.2.2 tw tfw
  exact ⟨_,_,bal,⟨h,⟨u,v,s,l⟩,t,ma,mb,nf,both⟩,⟨k,⟨u,v,s,l⟩,t,mp,mq,nf,both⟩⟩

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.common_pad
