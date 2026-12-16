module

public import EllipticOrdinarySecondaryForms
public import EllipticOrdinarySecondaryTotients
public import EllipticOrdinaryTarget

@[expose] public section

/-! Astra 6.2. The ordinary Deuring identity alone supplies a fixed
fraction of the original secondary elliptic triples, uniformly in the
second prime and the prime to avoid. -/
noncomputable section
namespace EllipticOrdinarySecondary
open Finset Real EllipticReducedKronecker EllipticTraceExceptions
open EllipticClassNumberTarget FastEllipticPublished FastEllipticTargetOnly
open EllipticOrdinaryTarget (OrdinaryDeuring ordinary_of_nonzero)
open GuardedEllipticTrial GuardedEllipticProbability
open EllipticOrdinarySecondaryTotients
open scoped Classical BigOperators
set_option maxHeartbeats 7000000
set_option maxRecDepth 11000

private def residues (a : ℕ) : Finset ℕ := (range a).filter a.Coprime

private def addresses (L r : ℕ) : Finset (Σ _ : ℕ,ℕ×ℕ) :=
  (denominators (L/4) r).sigma (fun a=>residues a×ˢ range (L/(2*a)))

private def goodTraces (q r L : ℕ) : Finset ℕ :=
  (Icc 1 L).filter (fun t=>(q+1-t).Coprime r)

private def genuineForms (q r L : ℕ) : Finset (Σ _ : ℕ, Form) :=
  (goodTraces q r L).sigma (fun t=>finiteForms ((t:ℤ)^2-4*(q:ℤ)))

private def taggedForm (q r : ℕ) (x : Σ _ : ℕ,ℕ×ℕ) : Σ _ : ℕ, Form :=
  let t:=EllipticOrdinarySecondaryForms.trace q r x.1 x.2.1 x.2.2
  ⟨t,EllipticOrdinarySecondaryForms.form q x.1 x.2.1 t⟩

private lemma address_data {L r a u j : ℕ} (h : Sigma.mk a (u,j)∈addresses L r) :
    (0<a ∧ a≤L/4 ∧ ¬r∣a) ∧ (u<a ∧ u.Coprime a) ∧ j<L/(2*a) := by
  obtain ⟨a₁,uv⟩ := mem_sigma.mp h
  obtain ⟨u₁,j₁⟩ := mem_product.mp uv
  obtain ⟨a₂,an⟩ := mem_filter.mp a₁
  obtain ⟨a₀,aL⟩ := mem_Icc.mp a₂
  obtain ⟨u₂,uc⟩ := mem_filter.mp u₁
  exact ⟨⟨a₀,aL,an⟩,⟨mem_range.mp u₂,uc.symm⟩,mem_range.mp j₁⟩

private lemma quarter {L a : ℕ} (ha : a≤L/4) : 4*a≤L :=
  (Nat.mul_le_mul_left _ ha).trans (Nat.mul_div_le _ _)

private lemma pair_weight {q r L : ℕ} (rp : r.Prime) (q0 : 0<q)
    (Lq : L≤q) (sq : L*L≤q) {x : Σ _ : ℕ,ℕ×ℕ} (hx : x∈addresses L r) :
    taggedForm q r x∈genuineForms q r L ∧ weight (taggedForm q r x).2=1/2 := by
  rcases x with ⟨a,u,j⟩
  obtain ⟨⟨a0,aL,ar⟩,⟨_ua,uc⟩,jL⟩ := address_data hx
  let t:=EllipticOrdinarySecondaryForms.trace q r a u j
  have tL : t≤L := EllipticOrdinarySecondaryForms.trace_le a0 jL
  have ts : t*t≤q := (Nat.mul_le_mul tL tL).trans sq
  have aRoom : 4*a*a<3*q := by
    have c := (Nat.mul_le_mul (quarter aL) (aL.trans (Nat.div_le_self _ _))).trans sq
    omega
  have tr := EllipticOrdinarySecondaryForms.trace_coprime rp a0 ar jL Lq (u:=u)
  have e := EllipticOrdinarySecondaryForms.form_reduced a0 ts aRoom
    (EllipticOrdinarySecondaryForms.trace_congruence (q:=q) (r:=r) (j:=j) a0 uc)
  exact ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨EllipticOrdinarySecondaryForms.trace_pos q r a u j,tL⟩,tr⟩,
    membership.mpr e.1⟩,e.2⟩

private lemma tag_injective {q r L : ℕ} {x y : Σ _ : ℕ,ℕ×ℕ}
    (hx : x∈addresses L r) (hy : y∈addresses L r) (h : taggedForm q r x=taggedForm q r y) : x=y := by
  rcases x with ⟨a,u,i⟩
  rcases y with ⟨b,v,j⟩
  have e := congrArg Sigma.fst h
  change EllipticOrdinarySecondaryForms.trace q r a u i=EllipticOrdinarySecondaryForms.trace q r b v j at e
  have f := congrArg (fun s : Σ _ : ℕ,Form=>s.2) h
  change EllipticOrdinarySecondaryForms.form q a u (EllipticOrdinarySecondaryForms.trace q r a u i)=
    EllipticOrdinarySecondaryForms.form q b v (EllipticOrdinarySecondaryForms.trace q r b v j) at f
  rw [←e] at f
  obtain ⟨⟨a0,_,_⟩,⟨uA,_⟩,_⟩ := address_data hx
  have vB := (address_data hy).2.1.1
  obtain ⟨rfl,rfl⟩ := EllipticOrdinarySecondaryForms.form_injective uA vB f
  obtain rfl := EllipticOrdinarySecondaryForms.trace_injective a0 e
  rfl

private lemma pair_count {L a : ℕ} (a0 : 0<a) (aL : a≤L/4) :
    (L:ℝ)/(4*(a:ℝ))≤((L/(2*a):ℕ):ℝ) := by
  let b:=L/(2*a)
  have bp : 1≤b := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) a0)).mpr (by
    have h:=quarter aL; omega)
  have rem := Nat.mod_lt L (Nat.mul_pos (by decide : 0<2) a0)
  have wt := Nat.div_add_mod L (2*a)
  change 2*a*b+L%(2*a)=L at wt
  have mb : 2*a≤(2*a)*b := by
    simpa only [mul_one] using Nat.mul_le_mul_left (2*a) bp
  have lc : L≤4*a*b := by
    have e : 4*a*b=2*a*b+2*a*b := by ring
    rw [e]
    omega
  have ap : (0:ℝ)<a := by exact_mod_cast a0
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) ap)).mpr
  rw [mul_comm]
  exact_mod_cast lc

private lemma address_count {L r : ℕ} (rp : r.Prime) :
    (L:ℝ)*((L/4:ℕ):ℝ)/288≤(addresses L r).card := by
  have card : ((addresses L r).card:ℝ)=
      ∑ a∈denominators (L/4) r,(a.totient:ℝ)*((L/(2*a):ℕ):ℝ) := by
    unfold addresses
    rw [card_sigma]
    push_cast
    simp only [card_product,card_range,residues,←Nat.totient_eq_card_coprime,Nat.cast_mul]
  have each (a : ℕ) (ha : a∈denominators (L/4) r) :
      (L:ℝ)/4*((a.totient:ℝ)/(a:ℝ))≤(a.totient:ℝ)*((L/(2*a):ℕ):ℝ) := by
    obtain ⟨a1,aL⟩:=mem_Icc.mp (mem_filter.mp ha).1
    calc
      _ = (a.totient:ℝ)*((L:ℝ)/(4*(a:ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pair_count a1 aL) (Nat.cast_nonneg _)
  have non : 0≤(L:ℝ)/4 := by positivity
  calc
    _ = (L:ℝ)/4*(((L/4:ℕ):ℝ)/72) := by ring
    _ ≤ (L:ℝ)/4*∑ a∈denominators (L/4) r,(a.totient:ℝ)/(a:ℝ) :=
      mul_le_mul_of_nonneg_left (selected_totients (L/4) r rp) non
    _ = ∑ a∈denominators (L/4) r,(L:ℝ)/4*((a.totient:ℝ)/(a:ℝ)) := mul_sum _ _ _
    _ ≤ _ := (sum_le_sum each).trans_eq card.symm

private lemma tag_mass {q r L : ℕ} (rp : r.Prime) (q0 : 0<q) (Lq : L≤q) (sq : L*L≤q) :
    ((addresses L r).card:ℝ)/2≤∑t∈goodTraces q r L,(H ((t:ℤ)^2-4*(q:ℤ)):ℝ) := by
  let A:=addresses L r
  let G:=genuineForms q r L
  have inside : A.image (taggedForm q r)⊆G := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact (pair_weight rp q0 Lq sq hx).1
  have weights : (∑ v∈A.image (taggedForm q r),(weight v.2:ℝ))=(A.card:ℝ)/2 := by
    rw [sum_image (fun _ hx _ hy h=>tag_injective hx hy h)]
    have e : (∑ x∈A,(weight (taggedForm q r x).2:ℝ))=∑ _x∈A,(1/2:ℝ) := by
      apply sum_congr rfl
      intro x hx
      rw [(pair_weight rp q0 Lq sq hx).2]
      norm_num
    rw [e,sum_const,nsmul_eq_mul]
    ring
  have all : (∑ v∈G,(weight v.2:ℝ))=∑t∈goodTraces q r L,(H ((t:ℤ)^2-4*(q:ℤ)):ℝ) := by
    dsimp only [G,genuineForms,H]
    push_cast
    exact (sum_sigma' _ _ (fun (_ : ℕ) (x : Form)=>(weight x:ℝ))).symm
  rw [←weights,←all]
  apply sum_le_sum_of_subset_of_nonneg inside
  intro v _ _
  unfold weight
  split_ifs <;> norm_num

private lemma productFloor {q : ℕ} (large : 64≤q) : q≤32*(q.sqrt*(q.sqrt/4)) := by
  let L:=q.sqrt
  let X:=L/4
  have big : 8≤L := Nat.le_sqrt.mpr (by simpa using large)
  have relax : L+1≤2*L := by omega
  have qL : q≤4*(L*L) := by
    have h := Nat.lt_succ_sqrt q
    change q<(L+1)*(L+1) at h
    exact h.le.trans ((Nat.mul_le_mul relax relax).trans_eq (by ring))
  have room : L≤8*X := by
    have m:=Nat.div_add_mod L 4
    have b:=Nat.mod_lt L (by decide : 0<4)
    have x : 2≤X := (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr (by simpa using big)
    change 4*X+L%4=L at m
    omega
  exact qL.trans ((Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left L room)).trans_eq (by ring))

private lemma small_mass {q r : ℕ} (q5 : 5≤q) (rp : r.Prime) :
    (1/2:ℝ)≤∑t∈goodTraces q r q.sqrt,(H ((t:ℤ)^2-4*(q:ℤ)):ℝ) := by
  let L:=q.sqrt
  have Lq : L≤q := Nat.sqrt_le_self _
  let t:=EllipticOrdinarySecondaryForms.trace q r 1 0 0
  have lp : 0<L/(2*1) := Nat.div_pos (Nat.le_sqrt.mpr (by omega)) (by decide)
  have tL : t≤L := EllipticOrdinarySecondaryForms.trace_le (by decide : 0<1) lp
  have tq : t*t≤q := (Nat.mul_le_mul tL tL).trans (Nat.sqrt_le _)
  have tG : t∈goodTraces q r L := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨EllipticOrdinarySecondaryForms.trace_pos q r 1 0 0,tL⟩,
        EllipticOrdinarySecondaryForms.trace_coprime rp (by decide : 0<1)
          (fun d=>rp.not_dvd_one d) lp Lq⟩
  have F := EllipticOrdinarySecondaryForms.form_reduced (by decide : 0<1) tq
    (by omega : 4*1*1<3*q) (one_dvd ((0:ℤ)^2-(t:ℤ)*0+(q:ℤ)))
  have mid : (1/2:ℚ)≤H ((t:ℤ)^2-4*(q:ℤ)) := by
    unfold H
    have g := single_le_sum (f:=weight) (fun x _=>by unfold weight; split_ifs <;> norm_num) (membership.mpr F.1)
    rwa [F.2] at g
  have h : (1/2:ℝ)≤(H ((t:ℤ)^2-4*(q:ℤ)):ℝ) := by
    have e : (((1/2:ℚ)):ℝ)≤(H ((t:ℤ)^2-4*(q:ℤ)):ℝ) := Rat.cast_le.mpr mid
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using e
  exact h.trans (single_le_sum (f:=fun x : ℕ=>(H ((x:ℤ)^2-4*(q:ℤ)):ℝ))
    (fun x _=>Rat.cast_nonneg.mpr (nonnegative ((x:ℤ)^2-4*(q:ℤ)))) tG)

private lemma mass {q r : ℕ} (q5 : 5≤q) (rp : r.Prime) :
    (q:ℝ)/18432≤∑t∈goodTraces q r q.sqrt,(H ((t:ℤ)^2-4*(q:ℤ)):ℝ) := by
  by_cases big : 64≤q
  · let L:=q.sqrt
    have f : (q:ℝ)≤32*((L:ℝ)*((L/4:ℕ):ℝ)) := by exact_mod_cast productFloor big
    have a := address_count (L:=L) rp
    have g := tag_mass (L:=L) rp (by omega : 0<q) (Nat.sqrt_le_self _) (Nat.sqrt_le _)
    linarith only [f,a,g]
  · have q64 : (q:ℝ)≤64 := by exact_mod_cast (show q≤64 by omega)
    exact (show (q:ℝ)/18432≤1/2 by linarith only [q64]).trans (small_mass q5 rp)

private lemma sqrt_strict {q : ℕ} (qp : q.Prime) : (q.sqrt:ℝ)<sqrt (q:ℝ) := by
  apply (lt_sqrt (Nat.cast_nonneg _)).mpr
  have lo := Nat.sqrt_le q
  have neq : q.sqrt*q.sqrt≠q := by
    intro eq
    have div : q.sqrt∣q := ⟨q.sqrt,eq.symm⟩
    rcases (Nat.dvd_prime qp).mp div with h|h
    · rw [h] at eq
      have := qp.two_le
      omega
    · have eq' : q*q=q := by simpa only [h] using eq
      have b : 2*q≤q*q := Nat.mul_le_mul_right q qp.two_le
      have c : 2*q≤q := b.trans_eq eq'
      exact (Nat.not_lt_of_ge c) (by have q0:=qp.pos; omega)
  have e : q.sqrt^2<q := by simpa only [pow_two] using lt_of_le_of_ne lo neq
  exact_mod_cast e

private lemma order_center {q t : ℕ} (qp : q.Prime) (t0 : 0<t) (tL : t≤q.sqrt) :
    centred q (q+1-t) ∧ q+1-t≠q+1 := by
  have tq : t≤q := tL.trans (Nat.sqrt_le_self _)
  have tr : (t:ℝ)≤(q.sqrt:ℝ) := by exact_mod_cast tL
  have sq := sqrt_strict qp
  have non : (0:ℝ)<t := by exact_mod_cast t0
  unfold centred
  rw [Nat.cast_sub (show t≤q+1 by omega),Nat.cast_add,Nat.cast_one]
  exact ⟨⟨by linarith only [tr,sq],by linarith only [tr,sq,non]⟩,by omega⟩

/-- At least `q³/73728` original secondary triples, with no level curve input. -/
theorem secondary (deuring : OrdinaryDeuring) (q : ℕ) [Fact q.Prime]
    (q3 : 3<q) (r : ℕ) (rp : r.Prime) :
    (q:ℝ)^3/73728≤(Nat.card {t : Draw (ZMod q) // SecondGood r t}:ℝ) := by
  let G:=goodTraces q r q.sqrt
  let S:=G.image (fun t=>q+1-t)
  have qp : q.Prime := Fact.out
  have q5 : 5≤q := by
    have ne : q≠4 := fun e=>(by decide : ¬Nat.Prime 4) (e ▸ qp)
    omega
  have cop : ∀m∈S,m.Coprime r := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp ht).2
  have same (t : ℕ) (ht : t∈G) :
      ((q:ℝ)^2/4)*(H ((t:ℤ)^2-4*(q:ℤ)):ℝ)≤(Nat.card (ModelOrders q {q+1-t}):ℝ) := by
    obtain ⟨t0,tL⟩ := mem_Icc.mp (mem_filter.mp ht).1
    obtain ⟨central,ordinary⟩ := order_center qp t0 tL
    have e := deuring q q3 (q+1-t) central (ordinary_of_nonzero qp central ordinary)
    rw [EllipticOrdinarySecondaryForms.order_discriminant (tL.trans (Nat.sqrt_le_self _))] at e
    rw [←e]
    exact rawOrderLower q (q+1-t) q3 central
  have capacity : (∑ t∈G,(Nat.card (ModelOrders q {q+1-t}):ℝ))=(Nat.card (ModelOrders q S):ℝ) := by
    rw [rawOrderSum,Nat.cast_sum]
    have bound (t : ℕ) (ht : t∈G) : t≤q :=
      (mem_Icc.mp (mem_filter.mp ht).1).2.trans (Nat.sqrt_le_self q)
    have inj (x : ℕ) (hx : x∈G) (y : ℕ) (hy : y∈G) (e : q+1-x=q+1-y) : x=y := by
      have h₁ := bound x hx
      have h₂ := bound y hy
      omega
    exact (sum_image (s:=G) (g:=fun t=>q+1-t) (f:=fun m : ℕ=>(Nat.card (ModelOrders q {m}):ℝ)) inj).symm
  calc
    _ = ((q:ℝ)^2/4)*((q:ℝ)/18432) := by ring
    _ ≤ ((q:ℝ)^2/4)*(∑ t∈G,(H ((t:ℤ)^2-4*(q:ℤ)):ℝ)) :=
      mul_le_mul_of_nonneg_left (mass q5 rp) (by positivity)
    _ = ∑ t∈G,((q:ℝ)^2/4)*(H ((t:ℤ)^2-4*(q:ℤ)):ℝ) := mul_sum _ _ _
    _ ≤ (Nat.card (ModelOrders q S):ℝ) := (sum_le_sum same).trans_eq capacity
    _ ≤ _ := by exact_mod_cast includeModels S cop

end EllipticOrdinarySecondary
set_option linter.hashCommand false in
#print axioms EllipticOrdinarySecondary.secondary
