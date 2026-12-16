module

public import BitYScreenThreshold

@[expose] public section

noncomputable section
namespace BitYScreen
open BitXCode BitYCost BitYPrivate
open BitXCode (index)
open SmallPart (Tree extract Factors verified)
open MainPrivateScreenReports (State Report)
open MainPrivateScreenScan (Counts Caps)
open BitCantorPaidTreeBound (potential)
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {N a b k w : ℕ} {i j : Fin 5} {ρ t u v : T}
open BitYPre (indexed)
open MainPrivateScreenReports (baseCutoff cutoff)
open BitYSeed (body exp priced)

def appendT (f g : T) := (T.mk (.literal appendFactors) g).app f
def extractT (x y : T) := (T.mk (.literal extractBody) x).app y

variable {p q : ℕ} {x y : T} {fs gs : Factors} {τ : Tree a}

theorem append_run (h : Within x ρ (factorsTree fs) p) (g : Within y ρ (factorsTree gs) q) :
    Within (appendT x y) ρ (factorsTree (fs++gs)) (p+q+14*fs.length+10) :=
  (Within.app (.mk .literal g) h (append_factors_counted fs gs)).mono (by omega)

theorem extract_run (h : Within x ρ (num b) p) (g : Within y ρ (smallTree τ) q) :
    Within (extractT x y) ρ (reportPair b τ) (p+q+extractPrice b τ+3) :=
  (Within.app (.mk .literal h) g (extract_counted b τ)).mono (by omega)

def joinState := T.mk (appendT (index 4).fst (appendT T.arg.fst T.outer.fst.fst))
  (T.mk T.outer.fst.snd (.literal proofData))

def afterCuts := (T.app joinState.lam (extractT (index 1).fst (index 2).fst)).lam.app
  (extractT T.arg.snd (index 1).snd.fst)

def updateBody := afterCuts.lam.app ((body cutoffFast).lam.app ((index 5).mk (index 2)))
def updateCode := lamN 6 updateBody

def updateEnv (N a : ℕ) (i : Fin 5) (s r ρ : T) :=
  frameN updateBody [num N,num a,.nil,num i.val,s,r] ρ

def updateBill (s : State a) (r : Report N i s.remaining) :=
  (N.size+2)^exp cutoffFast + extractPrice (baseCutoff N i) r.base +
  extractPrice (cutoff N i) r.fast + 14*s.factors.length + 14*(extract (baseCutoff N i) r.base).1.length+200

theorem updating (pos : 0<N) (s : State a) (r : Report N i s.remaining)
    (hs : StateR a s t) (hr : ReportR N i s.remaining r u) (ρ : T) :
    Within updateBody (updateEnv N a i t u ρ) (stateTree (BitLiteralWindowScan.update pos i s r))
      (updateBill s r) := by
  let e := updateEnv N a i t u ρ
  let b := baseCutoff N i
  let q := cutoff N i
  let p := T.pair (num b) (num q)
  let f := T.pair p (.pair afterCuts e)
  let step := joinState.lam.app (extractT (index 1).fst (index 2).fst)
  let g := T.pair (reportPair q r.fast) (.pair step f)
  let h := T.pair (reportPair b r.base) (.pair joinState g)
  have u₁ : Within (index 1).snd.fst f (smallTree r.fast) 6 := by
    rw [← show u.right.left=smallTree r.fast from hr.2.1]
    exact (indexed 1 (ρ:=f) (x:=u) rfl).snd.fst
  have u₂ : Within (index 2).fst g (smallTree r.base) 7 := by
    rw [← show u.left=smallTree r.base from hr.1]
    exact (indexed 2 (ρ:=g) (x:=u) rfl).fst
  have fs : Within (index 4).fst h (factorsTree s.factors) 11 := by
    rw [←factors_eq hs.1]
    exact (indexed 4 (ρ:=h) (x:=t) rfl).fst
  have A := extract_run (show Within T.arg.snd f (num q) 3 from Within.arg.right) u₁
  have B := extract_run (show Within (index 1).fst g (num b) 5 from Within.outer.left.left) u₂
  have arg : Within T.arg h (reportPair b r.base) 2 := .arg
  have old : Within T.outer.fst h (reportPair q r.fast) 4 := Within.outer.left
  have joined := append_run fs (append_run arg.left old.left)
  have c := (indexed 5 (ρ:=e) (x:=num N) rfl).mk (indexed 2 (ρ:=e) (x:=num i.val) rfl)
  have cuts : Within ((body cutoffFast).lam.app ((index 5).mk (index 2))) e p ((N.size+2)^exp cutoffFast+30) := by
    have z : p = Band.result ⟨N,i⟩ := by
      simp only [Band.result,p,b,q,BitLiteralWindowScan.base_eq pos,BitPrivateBandTest.tag_eq pos,cutoff]
    rw [z]
    exact (Within.app .lam c (priced cutoffFast ⟨N,i⟩ _)).mono (by simp only [Band.scale]; omega)
  rw [update_shape]
  exact (Within.app .lam cuts (.app .lam A (.app .lam B (.mk joined (.mk old.right .literal))))).mono
    (by unfold updateBill; unfold b q; omega)

abbrev UpdateRule : Rel (∀ {N a : ℕ}, 0<N → (i : Fin 5) → (s : State a) → Report N i s.remaining → State a) :=
  Arrow RN fun N => Arrow RN fun a => Arrow (Erased (0<N)) fun _ =>
    Arrow (RF 5) fun i => Arrow (StateR a) fun s =>
      Arrow (ReportR N i s.remaining) fun _ => StateR a

theorem update_rule (ρ : T) : Realizes UpdateRule (@BitLiteralWindowScan.update) updateCode ρ := by
  apply Realizes.lam
  rintro N _ rfl
  apply Realizes.lam
  rintro a _ rfl
  apply Realizes.lam
  rintro pos _ rfl
  apply Realizes.lam
  rintro i _ rfl
  apply Realizes.lam
  intro s t hs
  apply Realizes.lam
  intro r u hr
  exact ⟨_,(updating pos s r hs hr ρ).value,state_repr _⟩
end BitYScreen
#print axioms BitYScreen.update_rule
