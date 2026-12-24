import ConLecheX86.F2.Prove.Head.LetLE
import ConLecheX86.F2.Prove.Head.LetLR
import ConLecheX86.F2.Prove.Head.LamLE

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.LamL

open WmCode

section
variable [XHost] (L : Lim2) {W : KView} (hs : W.Stk) (K : EnvV → Nat → Bool → KnotH) (C : EnvV → Bool → KnotH → WmFns)
variable (n : Nat) (y : KArgs (KView.withEnv W) RunA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) (g : G W)

variable {L hs K C n y R ra t b g}
variable {T : MachineState → Prop} {M : Except Stop ((Handle × Bool) × RState)} {i : Nat} {wm : WMem (KView.withEnv W)}
variable {post : MachineState → Prop} {n₀ : Nat}

omit [XHost] in
/-- The blocks in front. -/
def upTo : Program := r0 ++ r1 ++ r2 ++ r3 ++ r4 ++ r5 ++ r6 ++ r7 ++ r8 ++ r9 ++ r10 ++ r11 ++ r12 ++ r13 ++ r14 ++ r14a ++ Ask.code ++ r15 ++ r16 ++ r17 ++ r18 ++ r19 ++ r20 ++ r21 ++
    r22 ++ r23 ++ r24 ++ r25 ++ r26 ++ r27 ++ r28 ++ r28y ++ r29 ++ r30 ++ r31 ++ r32 ++ r33 ++ r34 ++ r35 ++ r36 ++ r36a ++ r36b ++ r36c ++ r36d ++ r36e ++ r36es ++ r36ev ++ r36e0 ++ r36f ++ r36g ++ r36h ++ r36i ++ r36j ++ r36k ++ r36l ++ r37 ++ r38 ++ r39 ++ r40 ++ r41 ++ r42 ++
    r43 ++ r44 ++ r45 ++ r46 ++ r47 ++ r48 ++ r49 ++ r50 ++ r51 ++ r52 ++ r53 ++ r54 ++ r55 ++ r56 ++ r57 ++ r58 ++ r59 ++ r60 ++ r61 ++ r62 ++ r63 ++ r63q ++
    r64 ++ r65 ++ r66 ++ r67 ++ r68 ++ r69 ++ r70 ++ r71 ++ r72 ++ r73 ++ r74 ++ r75 ++ r76 ++ r77 ++ r78 ++ r79 ++ r80 ++ r81 ++ r82 ++ r83 ++ r84 ++
    r85 ++ r86 ++ r87 ++ r88 ++ r89 ++ r90 ++ r91 ++ r92 ++ r93 ++ r94 ++ r95 ++ r96

set_option maxRecDepth 20000 in
theorem code_split : code_wm_run =
    upTo ++ (code ++ (r110 ++ r111 ++ r112 ++ r113 ++ r114 ++ r115 ++
    r116 ++ r117 ++ r118 ++ r119 ++ r120 ++ r121 ++ r122)) := by
  unfold code_wm_run
  rw [← upTo]
  simp only [code, ← List.append_assoc]

/-- The two arms stand in the machine's text. -/
theorem infix_code {k : Nat} (hk : XInfixAt code_wm_run k) : ∃ k', XInfixAt code k' := by
  rw [code_split] at hk
  exact ⟨_, hk.append_right.append_left⟩

/-- All the regions of the arms' own table. -/
theorem regions (hk : XInfixAt code i) (hkp : StepKeeps L (runP K C n y)) (hfl : StepFalls L (runP K C n y)) {q₀ : MachineData}
    {kW : Nat} (hkW : XInfixAt WmCode.code_wm_run kW)
    (hend : EndsAt t R post) (hlv : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv"))
    (h : Facts L hs K C wm n y t b M .ldisp g q₀) (hms : wmMeas g.σ.store g.φ .ldisp g.s ≤ n₀ + 1) (c : ACut) :
    (cuts L K C n y R ra t b g).Region ((ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post n₀) c :=
  match c with
  | .lam => r_lam hk hkp hfl hkW hend hlv h hms
  | .lett v bd => r_let hk hkp hfl hkW hend hlv h hms v bd
  | .env k => r_env hk h k
  | .peel t' e' => r_peel hk hkp hfl hend hlv h hms t' e'
  | .rest A1 w1 t' e' b0 k => r_rest hk hkp hfl h hms A1 w1 t' e' b0 k
  | .letEnv A0 w1 bd k => r_letEnv hk h A0 w1 bd k
  | .letBody A1 w1 bd => r_letBody hk hkp hfl h hms A1 w1 bd
  | .letPut A' w1 cx bd => r_letPut hk h A' w1 cx bd
  | .letRec lw v bd => r_letRec hk h lw v bd

/-- **The arm of a lambda whose levels are still to come.** -/
theorem arm_llam {k : Nat} (hk : XInfixAt code_wm_run k) (hkp : StepKeeps L (runP K C n y)) (hfl : StepFalls L (runP K C n y))
    (hend : EndsAt t R post) (hlv : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv")) (ty bd : Handle) :
    (ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Region post (.arm true (.lam ty bd) g) := by
  intro s hpre m hmem
  obtain ⟨h, hv, -⟩ := hpre
  obtain ⟨k', hk'⟩ := infix_code hk
  exact (cuts L K C n y R ra t b g).runs_label (regions hk' hkp hfl hk hend hlv h (by show wmMeas g.σ.store g.φ .ldisp g.s ≤ wmMeas g.σ.store g.φ .ldisp g.s - 1 + 1; lia)) .lam rfl
    ⟨⟨h.rbp, h.rsp, h.df, h.r14, h.r15⟩, h.head.1, h.head.2.1, h.head.2.2.1, ty, bd, hv⟩ hmem

/-- **The arm of a let whose levels are still to come.** -/
theorem arm_llet {k : Nat} (hk : XInfixAt code_wm_run k) (hkp : StepKeeps L (runP K C n y)) (hfl : StepFalls L (runP K C n y))
    (hend : EndsAt t R post) (hlv : (lvC (KView.withEnv W) (fun fe => (C fe y.e (K fe n y.e)).lv) n).Meets 0 (Kraken.Labels.label! "asks_wm_lv")) (ty v bd : Handle) :
    (ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Region post (.arm true (.letE ty v bd) g) := by
  intro s hpre m hmem
  obtain ⟨h, hv, -⟩ := hpre
  obtain ⟨k', hk'⟩ := infix_code hk
  exact (cuts L K C n y R ra t b g).runs_label (regions hk' hkp hfl hk hend hlv h (by show wmMeas g.σ.store g.φ .ldisp g.s ≤ wmMeas g.σ.store g.φ .ldisp g.s - 1 + 1; lia)) (.lett v bd) rfl
    ⟨⟨h.rbp, h.rsp, h.df, h.r14, h.r15⟩, h.head.1, h.head.2.1, h.head.2.2.1, ty, hv⟩ hmem

end

end ConLecheX86.F2.Prove.Head.LamL
