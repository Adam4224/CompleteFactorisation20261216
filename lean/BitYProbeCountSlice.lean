module

public import BitYProbeCountBits
public import BitYProbeCountLayout

@[expose] public section

/-! Uniform polynomial evaluation of each type of packed slice. -/
namespace BitYProbeCount
open BitXCode BitYCost BitYFeasible BitYMetadata NativeProbeFairBits NativeProbePackedBits
open NativeProbeLazyRoots (Rank Address)
variable {S U : Type} {e : S → T} {e' : U → T} {w : S → ℕ} {l : S → Layout}

structure Dimensions (e : S → T) (w : S → ℕ) (l : S → Layout) : Prop where
  size : Small w (fun s => (l s).size)
  exp : Num e w (fun s => (l s).e)
  degree : Num e w (fun s => (l s).d)
  trials : Num e w (fun s => (l s).b)

theorem Dimensions.ctx (h : Dimensions e w l) : Fast e w (fun s => (l s).ctx) :=
  h.exp.fast.pair (h.degree.fast.pair h.trials.fast)

theorem Dimensions.of_ctx (sz : Small w (fun s => (l s).size))
    (h : Fast e w (fun s => (l s).ctx)) : Dimensions e w l := by
  unfold Layout.ctx at h
  exact ⟨sz,.of_small (sz.mono (by intro s; unfold Layout.size; omega)) h.left,
    .of_small (sz.mono (by intro s; unfold Layout.size; omega)) h.right.left,
    .of_small (sz.mono (by intro s; unfold Layout.size; omega)) h.right.right⟩

theorem Dimensions.bind (h : Dimensions e w l) (r : U → S)
    (b : Fast e' (fun u => w (r u)) (fun u => e (r u))) :
    Dimensions e' (fun u => w (r u)) (fun u => l (r u)) :=
  ⟨h.size.pull r,h.exp.bind r b,h.degree.bind r b,h.trials.bind r b⟩

theorem Dimensions.span (h : Dimensions e w l) : Num e w (fun s => (l s).span) := by
  have a := (Num.const 2).clog h.degree
  exact (Num.branch h.exp a a h.exp).eq (by
    intro s
    simp only [Layout.span,width,NativeProbeLiteralProposal.wordSize,
      NativeProbeBinaryScalar.width,Nat.clog_pow _ _ (by decide : 1 < 2)]
    split <;> omega)

theorem Dimensions.smallSpan (h : Dimensions e w l) : Small w (fun s => (l s).span) :=
  h.size.mono (by
    intro s
    simp only [Layout.span,width,NativeProbeLiteralProposal.wordSize,Layout.size,
      NativeProbeBinaryScalar.width,Nat.clog_pow _ _ (by decide : 1 < 2)]
    have : Nat.clog 2 (l s).d ≤ (l s).d := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    omega)

theorem Dimensions.smallCap (h : Dimensions e w l) : Small w (fun s => (l s).cap) := by
  have d : Small w (fun s => (l s).d) := h.size.mono (by intro s; unfold Layout.size; omega)
  have b : Small w (fun s => (l s).b) := h.size.mono (by intro s; unfold Layout.size; omega)
  have e' : Small w (fun s => (l s).e-1) := h.size.mono (by intro s; unfold Layout.size; omega)
  have q := b.mul h.smallSpan
  exact e'.add (((d.mul (b.mul d)).mul q).add q)

theorem Dimensions.cap (h : Dimensions e w l) : Num e w (fun s => (l s).cap) := by
  have q := h.trials.mul h.span
  exact (h.exp.sub (.const 1)).add (((h.degree.mul (h.trials.mul h.degree)).mul q).add q)

theorem Dimensions.choice (h : Dimensions e w l) (f : ∀ s, Bits (l s).cap)
    (hf : Fast e w (fun s => .bits (List.ofFn (f s)))) :
    Num e w (fun s => ((l s).unpack (f s)).1.val) := by
  have lim : Small w (fun s => (l s).e-1) := h.size.mono (by intro s; unfold Layout.size; omega)
  exact select hf h.smallCap (h.exp.sub (.const 1)) lim
    (fun s => (l s).choice) (elemI e lim)

theorem Dimensions.idx (h : Dimensions e w l) (f : ∀ s, Bits (l s).cap)
    (hf : Fast e w (fun s => .bits (List.ofFn (f s))))
    (j : ∀ s, Fin (l s).b) (hj : Num e w (fun s => (j s).val)) :
    Num e w (fun s => (((l s).unpack (f s)).2.1 (j s)).val) := by
  let r := fun u : Index (fun s => (l s).span) => u.1
  have base := elemBase e (fun s => (l s).span) w
  have d := h.bind r base
  have i := elemI e h.smallSpan
  have q := (d.degree.mul (d.trials.mul d.degree)).mul (d.trials.mul d.span)
  exact select hf h.smallCap h.span h.smallSpan (fun s => (l s).idx (j s))
    ((d.exp.sub (.const 1)).add (q.add (i.add (d.span.mul (hj.bind r base)))))


theorem Dimensions.rankNum (h : Dimensions e w l) (r : ∀ s, Rank (l s).d)
    (hr : Fast e w (fun s => rankTree (r s))) :
    Num e w (fun s => (rank (l s).d (l s).hd (r s)).val) := by
  apply Num.of_small (h.size.mono (by
    intro s
    have := (rank (l s).d (l s).hd (r s)).isLt
    unfold Layout.size
    omega))
  obtain ⟨p,cost,hp,ep⟩ := hr
  obtain ⟨q,_,hq,eq⟩ := (h.degree.sub (.const 2)).fast
  let b := T.branch (.snd p) (.literal (num 0)) (.literal (num 1))
  have fee := (((hp.add hp).add hq).add ((Small.const 15).mul h.degree.width)).add (.const 100)
  refine ⟨.branch (.fst p) (.snd p) (.app (.app addCode q) b),_,fee,?_⟩
  intro s c
  obtain ⟨_,hp',pa⟩ := ep s c
  obtain ⟨_,hq',qa⟩ := eq s c
  dsimp only at *
  cases hr : r s with
  | inl i =>
    rw [hr] at pa
    exact (Within.no (exact_cost pa).left (exact_cost pa).right).mono (by omega)
  | inr a =>
    rw [hr] at pa
    have digit : Within b (.pair (e s) c) (num a.toNat) (cost s + 3) := by
      cases a
      · exact (Within.no (exact_cost pa).right .literal).mono (by omega)
      · exact (Within.yes (exact_cost pa).right .literal).mono (by omega)
    obtain ⟨_,hb,eb⟩ := digit
    have val : (rank (l s).d (l s).hd (.inr a)).val = (l s).d-2+a.toNat := by
      cases a <;> rfl
    rw [val]
    have small := Nat.size_le_size (Nat.sub_le (l s).d 2)
    have size : a.toNat.size ≤ 1 := by cases a <;> decide
    exact (Within.yes (exact_cost pa).left (BitYArithmetic.add_counted qa eb)).mono (by omega)

theorem Dimensions.root (h : Dimensions e w l) (f : ∀ s, Bits (l s).cap)
    (hf : Fast e w (fun s => .bits (List.ofFn (f s))))
    (a : ∀ s, (l s).Addr) (ha : Fast e w (fun s => addrTree (a s)))
    (j : ∀ s, Fin (l s).b) (hj : Num e w (fun s => (j s).val)) :
    Num e w (fun s => (((l s).unpack (f s)).2.2 (a s) (j s)).val) := by
  unfold addrTree at ha
  have fuel := Num.of_small (h.size.mono (g:=fun s => (a s).1.val) (by
    intro s
    have := (a s).1.isLt
    unfold Layout.size
    omega)) ha.left
  have trial := Num.of_small (h.size.mono (g:=fun s => (a s).2.1.val) (by
    intro s
    have := (a s).2.1.isLt
    unfold Layout.size
    omega)) ha.right.left
  have rank' := h.rankNum (fun s => (a s).2.2) ha.right.right
  have address := (rank'.add (h.degree.mul trial)).add ((h.trials.mul h.degree).mul fuel)
  have start := (h.trials.mul h.span).mul address
  let r := fun u : Index (fun s => (l s).span) => u.1
  have base := elemBase e (fun s => (l s).span) w
  have d := h.bind r base
  have i := elemI e h.smallSpan
  exact select hf h.smallCap h.span h.smallSpan (fun s => (l s).root (a s) (j s))
    ((d.exp.sub (.const 1)).add ((i.add (d.span.mul (hj.bind r base))).add (start.bind r base)))

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.Dimensions.root
