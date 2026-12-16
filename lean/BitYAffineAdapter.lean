module

public import BitYAffineExact
public import BitYSetupRun

@[expose] public section

/-! Seven arguments of the numerical rational prefix, in source order.
The test fee is only required on the interval up to the height. -/
namespace BitYAffine
open BitXCode BitYCost BitYPre BitYFeasible
open BitYProbeCount (lambdas)
open BitXCode (index)
open BitYSetup.Field (OutcomeR)
set_option maxRecDepth 20000
set_option maxHeartbeats 3900000
noncomputable section

structure Data where
  N : ℕ
  M : ℕ
  p : ℕ
  o : ℕ
  test : ℕ → Bool
  v : T
  bits : List Bool
  K : ℕ
  call : ∀ j, j ≤ M → Call v (num j) (.bit (test j)) K

def input (s : Data) := T.pair (num s.N) (.pair (num s.M) (.pair (num s.p)
  (.pair (num s.o) (.pair s.v (.bits s.bits)))))
def weight (s : Data) := s.N.size+s.M.size+s.p+s.o+s.K
def answer (s : Data) := result s.N s.M s.p s.o s.test s.bits

theorem ready : Fast input weight answer := by
  have a : Fast input weight (fun s => .pair (num s.N) (.pair (num s.M) (.pair (num s.p)
      (.pair (num s.o) (.pair s.v (.bits s.bits)))))) := Fast.input
  have n : Num input weight Data.N := ⟨Small.scale.mono (by intro s; unfold weight; omega),a.left⟩
  have m : Num input weight Data.M := ⟨Small.scale.mono (by intro s; unfold weight; omega),a.right.left⟩
  have p : Small weight Data.p := Small.scale.mono (by intro s; unfold weight; omega)
  have o : Small weight Data.o := Small.scale.mono (by intro s; unfold weight; omega)
  have k : Small weight Data.K := Small.scale.mono (by intro s; unfold weight; omega)
  exact result_fast n m (Num.of_small p a.right.right.left) p
    (Num.of_small o a.right.right.right.left) o a.right.right.right.right.right
    a.right.right.right.right.left k Data.call

def exponent := BitYSeed.exp ready
def body := T.app (.lam (BitYSeed.body ready)) (.mk (index 6) (.mk (index 5) (.mk (index 4)
  (.mk (index 3) (.mk (index 1) .arg)))))
def program := lambdas 7 body

def captured (s : Data) (ρ : T) :=
  let push := BitYProbeCount.frame
  push (.bits s.bits) body (push s.v (lambdas 1 body)
    (push .nil (lambdas 2 body) (push (num s.o) (lambdas 3 body)
      (push (num s.p) (lambdas 4 body) (push (num s.M) (lambdas 5 body)
        (push (num s.N) (lambdas 6 body) ρ))))))

theorem invoke (s : Data) (ρ : T) :
    Within body (captured s ρ) (answer s) ((weight s+2)^exponent+60) := by
  have a := exact_cost (BitYTrie.frame_counted 6 (num s.N) (ρ:=captured s ρ) rfl)
  have b := exact_cost (BitYTrie.frame_counted 5 (num s.M) (ρ:=captured s ρ) rfl)
  have c := exact_cost (BitYTrie.frame_counted 4 (num s.p) (ρ:=captured s ρ) rfl)
  have d := exact_cost (BitYTrie.frame_counted 3 (num s.o) (ρ:=captured s ρ) rfl)
  have f := exact_cost (BitYTrie.frame_counted 1 s.v (ρ:=captured s ρ) rfl)
  refine (Within.app .lam (a.mk (b.mk (c.mk (d.mk (f.mk Within.arg)))))
    (BitYSeed.priced ready s _)).mono ?_
  unfold exponent
  omega

theorem program_counted {N M p o K : ℕ} [NeZero N] {test : ℕ → Bool} {v : T}
    {xs : List Bool} {a b c d e f g ρ : T} {i j k l m n t : ℕ}
    (hN : Within a ρ (num N) i) (hm : Within b ρ (num M) j)
    (hp : Within c ρ (num p) k) (ho : Within d ρ (num o) l)
    (hi : Within e ρ .nil m) (hf : Within f ρ v n) (hx : Within g ρ (.bits xs) t)
    (cost : ∀ u, u ≤ M → Call v (num u) (.bit (test u)) K) :
    Within (.app (.app (.app (.app (.app (.app (.app program a) b) c) d) e) f) g) ρ
      (encode (BitNumericalRationalSetup.run N M p o test xs))
      (i+j+k+l+m+n+t+(N.size+M.size+p+o+K+2)^exponent+80) := by
  let s : Data := ⟨N,M,p,o,test,v,xs,K,cost⟩
  rw [← result_eq]
  refine (Within.app (Within.app (Within.app (Within.app (Within.app
    (Within.app (Within.app .lam hN .lam) hm .lam) hp .lam) ho .lam)
    hi .lam) hf .lam) hx (invoke s ρ)).mono ?_
  dsimp only [weight,s]
  omega

abbrev Relation :=
  Arrow RN fun N => Arrow RN fun _ => Arrow RN fun _ => Arrow RN fun _ =>
  Arrow (BitXCode.Erased (NeZero N)) fun [NeZero N] =>
  Arrow (Arrow RN fun _ => RB) fun _ => Arrow (RL RB) fun _ =>
    RO (RP (OutcomeR N (RP RN RN)) (RL RB))

theorem realizes (ρ : T) :
    Realizes Relation (@BitNumericalRationalSetup.run) program ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro M _ rfl
  apply Realizes.lam
  rintro p _ rfl
  apply Realizes.lam
  rintro o _ rfl
  apply Realizes.lam
  rintro inst _ rfl
  apply Realizes.lam
  intro test v hv
  apply Realizes.lam
  intro bits w hw
  rw [BitYCoin.input_repr bits w hw]
  have each (i : ℕ) : ∃ k, Call v (num i) (.bit (test i)) k := by
    obtain ⟨_,he,rfl⟩ := hv i _ rfl
    exact BitYBird.call_exists he
  choose cost law using each
  let K := (Finset.range (M+1)).sup cost
  have paid : ∀ i, i ≤ M → Call v (num i) (.bit (test i)) K :=
    fun i h => (law i).mono (Finset.le_sup (f:=cost) (Finset.mem_range.mpr (by omega)))
  let s : Data := ⟨N,M,p,o,test,v,bits,K,paid⟩
  refine ⟨_,?_,encode_ok _⟩
  rw [← result_eq]
  exact (invoke s ρ).value

end
end BitYAffine
#print axioms BitYAffine.realizes
#print axioms BitYAffine.program_counted
