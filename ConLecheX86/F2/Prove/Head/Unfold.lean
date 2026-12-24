import ConLecheX86.F2.Prove.Head.Clink
import ConLecheX86.F2.Prove.Head.Defn
import ConLecheX86.F2.Prove.Head.Lim
import ConLecheX86.F2.Prove.Head.LimE
import ConLecheX86.F2.Prove.Head.DefnX

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head

/-- **What the unfolding of a constant asks** of the view, of the machine's functions and of the routine it calls. -/
structure UnfoldOK [XHost] {W : KView} (hs : W.Stk) (C : EnvV → Bool → KnotH → WmFns) (wm : WMem (KView.withEnv W)) : Prop where
  name : NameOK W C
  kept : ValT9 W
  raw : ∀ (fe : EnvV) (e : Bool) (k : KnotH) (c : Handle), (C fe e k).askRaw c = askRawM c
  gen : ∀ (k : (KView.withEnv W).Kept) ws, wm.gen (hs.setCnt k ws) = wm.gen k ∧ wm.walk (hs.setCnt k ws) = wm.walk k
  val : (ConLecheX86.F2.Prove.F7.asksConstValK (KView.withEnv W)).Meets 0 (Kraken.Labels.label! "asks_const_val")

section
open WmCode

/-- The blocks in front. -/
def upToDefn : Program := r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ r8 ++ r9 ++ r10 ++ r11 ++ r12 ++ r13 ++ r14 ++ r14a ++ Ask.code ++ r15 ++ r16

set_option maxRecDepth 20000 in
/-- The unfolding stands in the machine's text. -/
theorem infix_codeD [XHost] {k : Nat} (hk : XInfixAt code_wm_run k) : ∃ k', XInfixAt codeD k' := by
  have h : code_wm_run = upToDefn ++ (codeD ++
    (r28 ++ r28y ++ r29 ++ r30 ++ r31 ++ r32 ++ r33 ++ r34 ++ r35 ++ r36 ++ r36a ++ r36b ++ r36c ++ r36d ++ r36e ++ r36es ++ r36ev ++ r36e0 ++ r36f ++ r36g ++ r36h ++ r36i ++ r36j ++ r36k ++ r36l ++ r37 ++ r38 ++ r39 ++ r40 ++ r41 ++ r42 ++
    r43 ++ r44 ++ r45 ++ r46 ++ r47 ++ r48 ++ r49 ++ r50 ++ r51 ++ r52 ++ r53 ++ r54 ++ r55 ++ r56 ++ r57 ++ r58 ++ r59 ++ r60 ++ r61 ++ r62 ++ r63 ++ r63q ++
    r64 ++ r65 ++ r66 ++ r67 ++ r68 ++ r69 ++ r70 ++ r71 ++ r72 ++ r73 ++ r74 ++ r75 ++ r76 ++ r77 ++ r78 ++ r79 ++ r80 ++ r81 ++ r82 ++ r83 ++ r84 ++
    r85 ++ r86 ++ r87 ++ r88 ++ r89 ++ r90 ++ r91 ++ r92 ++ r93 ++ r94 ++ r95 ++ r96 ++ r97 ++ r98 ++ r99 ++ r100 ++ r101 ++ r102 ++ r103 ++ r104 ++
    r105 ++ r106 ++ r107 ++ r108 ++ r109 ++ r110 ++ r111 ++ r112 ++ r113 ++ r114 ++ r115 ++
    r116 ++ r117 ++ r118 ++ r119 ++ r120 ++ r121 ++ r122)) := by
    unfold code_wm_run
    rw [← upToDefn]
    simp only [codeD, ← List.append_assoc]
  rw [h] at hk
  exact ⟨_, hk.append_right.append_left⟩

end

variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns} {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} {M : Except Stop ((Handle × Bool) × RState)}

/-- All the regions of the inside. -/
theorem dregions {k : Nat} (hk : XInfixAt codeD k) (hK : StepKeeps L (runP K C n y)) (hF : StepFalls L (runP K C n y)) {post : MachineState → Prop} {n₀ : Nat}
    (hend : EndsAt t R post) (hU : UnfoldOK hs C wm) {l : Lab} {g : G W} {q₀ : MachineData} (h : Facts L hs K C wm n y t b M l g q₀)
    (hm : wmMeas g.σ.store g.φ l g.s ≤ n₀ + 1) (i : DCut W) :
    (dcuts L K C wm n y R ra t b l g).Region ((cuts L hs K C wm n y R ra t b M).Tgt post n₀) i :=
  match i with
  | .v g' v => r_dv hk hK hF h hm g' v
  | .c g' => r_dc hk hU.val hend h g'
  | .x g' cv x hint => r_dx hk hK hF hU.raw hU.gen h hm g' cv x hint
  | .d g' us cv x hint => r_dd hk hK hF hU.kept h hm g' us cv x hint
  | .k g' us cv x hint => r_dk hk hK hF hU.kept h hm g' us cv x hint

theorem clink_region {k : Nat} (hk : XInfixAt WmCode.code_wm_run k) (hK : StepKeeps L (runP K C n y)) (hF : StepFalls L (runP K C n y)) (hU : UnfoldOK hs C wm)
    {post : MachineState → Prop} (hend : EndsAt t R post) (g : G W) : (cuts L hs K C wm n y R ra t b M).Region post (.lab .clink g) := by
  obtain ⟨k', hk'⟩ := infix_codeD hk
  exact r_clink hk' hK hF hU.name g fun h hm i => dregions hk' hK hF hend hU h hm i

/-- **A constant met with no unfolding left**: the region at `wm_run__c_lim`. -/
theorem lim_region {k : Nat} (hk : XInfixAt WmCode.code_wm_run k) (hK : StepKeeps L (runP K C n y)) (hF : StepFalls L (runP K C n y)) (hU : UnfoldOK hs C wm)
    {post : MachineState → Prop} (hend : EndsAt t R post) (g : G W) : (cuts L hs K C wm n y R ra t b M).Region post (.lab .lim g) := by
  obtain ⟨k', hk'⟩ := infix_codeD hk
  exact r_lim hk' hK hF hU.name g fun h hm i => dregions hk' hK hF hend hU h hm i

end ConLecheX86.F2.Prove.Head
