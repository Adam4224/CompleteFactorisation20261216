module

public import BitYRetainGaussScalar
public import BitXStruct

@[expose] public section

/-! A standalone scalar callback with the same relation as the
chronological slot. The two vector tails can be arbitrary. -/
namespace BitYRetainGauss
open BitXCode BitYCost
open BitXCode (index)
open BitYPre (indexed)
open BitYBackend (Rate Cost)
open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

abbrev coords (d : ℤ) : Rel (Zsqrtd d) := fun z =>
  more (RI z.re) (more (RI z.im) (fun _=>True))

abbrev Rule := Arrow RN fun n => Arrow RN fun _ => Arrow RI fun d =>
  Arrow (coords d) fun _ => Arrow (coords d) fun _ => RZ n

def pack (x : T) := T.mk x.fst (.mk x.snd.fst (.literal .nil))
def body := scalar (index 4) (index 3) (pack (index 1)) (pack (index 0))
def code := body.lam.lam.lam.lam.lam

variable {N t i j k l m : ℕ} {P Q D X Y ρ x y : T} {d : ℤ} {z w : Zsqrtd d}

theorem packed (r : coords d z x) (h : Within X ρ x i) :
    Within (pack X) ρ (vector z) (2*i+6) := by
  have a : x.left=integer z.re := r.1
  have b : x.right.left=integer z.im := r.2.1
  unfold vector
  rw [←a,←b]
  exact (Within.mk h.fst (h.snd.fst.mk .literal)).mono (by omega)

theorem evaluate (r : coords d z x) (s : coords d w y)
    (hn : Within P ρ (num N) i) (ht : Within Q ρ (num t) j)
    (h : Within X ρ x k) (g : Within Y ρ y l) :
    Realizes (RZ N) (PrivateChronological.readScalar N t z w)
      (scalar P Q (pack X) (pack Y)) ρ := by
  have a : Realizes RN N P ρ := ⟨_,hn.value,rfl⟩
  have b : Realizes RN t Q ρ := ⟨_,ht.value,rfl⟩
  have zr : Realizes RI z.re (pack X).fst ρ := ⟨_,(packed r h).left.value,rfl⟩
  have zi : Realizes RI z.im (pack X).snd.fst ρ := ⟨_,(packed r h).right.left.value,rfl⟩
  have wr : Realizes RI w.re (pack Y).fst ρ := ⟨_,(packed s g).left.value,rfl⟩
  have wi : Realizes RI w.im (pack Y).snd.fst ρ := ⟨_,(packed s g).right.left.value,rfl⟩
  have p := ((int_mul ρ).app zr).app wi
  have q := ((int_mul ρ).app zi).app wr
  have det := ((int_sub ρ).app p).app q
  have inv := ((zmod_inv ρ).app a).app (((zmod_intCast ρ).app a).app det)
  have mul := (zmod_mul ρ).app a
  have left := (mul.app (((zmod_intCast ρ).app a).app zr)).app inv
  exact (mul.app left).app (((zmod_natCast ρ).app a).app b)

theorem rule (ρ : T) : Realizes Rule (@PrivateChronological.readScalar) code ρ := by
  apply Realizes.lam
  rintro n _ rfl
  apply Realizes.lam
  rintro t _ rfl
  apply Realizes.lam
  rintro d _ rfl
  apply Realizes.lam
  intro z x r
  apply Realizes.lam
  intro w y s
  refine evaluate (P:=index 4) (Q:=index 3) (X:=index 1) (Y:=index 0) (N:=n) (t:=t) (i:=10) (j:=8) (k:=4) (l:=2) r s ?_ ?_ ?_ ?_
  · exact indexed 4 rfl
  · exact indexed 3 rfl
  · exact indexed 1 rfl
  · exact indexed 0 rfl

def price (N : ℕ) := fee N (width N)+200

def env (ρ : T) (N t : ℕ) (d : ℤ) (x y : T) :=
  T.pair y (.pair body (.pair x (.pair body.lam (.pair (integer d)
    (.pair body.lam.lam (.pair (num t) (.pair body.lam.lam.lam
      (.pair (num N) (.pair body.lam.lam.lam.lam ρ)))))))))

theorem counted (I J : Reduced N) :
    let d := KalaiClassLaw.disc N
    let out := PairCode.reduce d (.ofAccepted I) (.ofAccepted J)
    let z := out.2.1
    let w := out.2.2
    coords d z x → coords d w y →
    Within P ρ (num N) i → Within Q ρ (num J.a) j → Within D ρ (integer d) k →
    Within X ρ x l → Within Y ρ y m →
    Within (.app (.app (.app (.app (.app code P) Q) D) X) Y) ρ
      (residue N (PrivateChronological.readScalar N J.a z w)) (i+j+k+l+m+price N) := by
  intro d out z w r s hn ht hd hx hy
  let e := env ρ N J.a d x y
  have a := indexed 4 (ρ:=e) (x:=num N) rfl
  have b := indexed 3 (ρ:=e) (x:=num J.a) rfl
  have c := packed r (indexed 1 (ρ:=e) (x:=x) rfl)
  have f := packed s (indexed 0 (ρ:=e) (x:=y) rfl)
  have use := actual I J a b c f
  exact (Within.app (.app (.app (.app (.app .lam hn .lam) ht .lam) hd .lam) hx .lam) hy use).mono
    (by unfold price; omega)

theorem price_rate (X : ℕ→Type) : Rate (X:=X) 0 (fun N _=>price N) := by
  have c := Rate.c (X:=X)
  have n := Rate.bits (X:=X)
  have h := ((c 5).left n).add (c 18)
  have u := ((h.left (((c 64).left h).add (c 60))).add ((c 30).left (h.add h))).add (c 96)
  have area := (((c 2).left u).add ((c 544).left h)).add (c 180)
  have q := ((c 159).left n).add (c 192)
  have dv := ((h.left q).add ((c 136).left (h.add n))).add (c 186)
  have l := coeff_rate n
  have di := ((l.left q).add ((c 136).left (l.add n))).add (c 186)
  have gcd : Rate (X:=X) 0 (fun N _=>BitYArithmetic.xgcdCost N.size) :=
    (bez_rate n).mono (Filter.Eventually.of_forall fun _ _=>by unfold bezCost; omega)
  have inv := (gcd.add di).add (c 8)
  have basic := (c 700).left ((n.add (c 1)).pow 2)
  have subtotal := ((area.add ((c 2).left dv)).add ((c 2).left basic)).add inv
  exact ((subtotal.add (h.left q)).add (c 250)).add (c 200)

end BitYRetainGauss
#print axioms BitYRetainGauss.rule
#print axioms BitYRetainGauss.counted
#print axioms BitYRetainGauss.price_rate
