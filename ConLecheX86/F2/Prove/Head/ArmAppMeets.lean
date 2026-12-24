import ConLecheX86.F2.Prove.Head.ArmAppO
import ConLecheX86.F2.Prove.Head.ArmAppR
import ConLecheX86.F2.Prove.Head.ArmAppF

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.ArmApp

open WmCode

section
variable [XHost] {L : Lim2} {W : KView} {hs : W.Stk} {K : EnvV → Nat → Bool → KnotH} {C : EnvV → Bool → KnotH → WmFns}
variable {wm : WMem (KView.withEnv W)}
variable {n : Nat} {y : KArgs (KView.withEnv W) RunA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64}
variable {M : Except Stop ((Handle × Bool) × RState)} {n₀ : Nat}
variable {post : MachineState → Prop} {i : Nat} {lr : EnvV → Handle → Handle → Array Handle → RM Handle}
open ConLecheX86.F2.Prove.F7.Infer.Body.App (end_any)

omit [XHost] in
/-- The blocks in front. -/
def upTo : Program := r0 ++ r1 ++ r2

set_option maxRecDepth 20000 in
theorem code_split : code_wm_run =
    upTo ++ (code ++ (
    r11 ++ r12 ++ r13 ++ r14 ++ r14a ++ Ask.code ++ r15 ++ r16 ++ r17 ++ r18 ++ r19 ++ r20 ++ r21 ++ r22 ++ r23 ++ r24 ++ r25 ++ r26 ++ r27 ++ r28 ++ r28y ++ r29 ++ r30 ++
    r31 ++ r32 ++ r33 ++ r34 ++ r35 ++ r36 ++ r36a ++ r36b ++ r36c ++ r36d ++ r36e ++ r36es ++ r36ev ++ r36e0 ++ r36f ++ r36g ++ r36h ++ r36i ++ r36j ++ r36k ++ r36l ++ r37 ++ r38 ++ r39 ++ r40 ++ r41 ++ r42 ++ r43 ++ r44 ++ r45 ++ r46 ++ r47 ++ r48 ++ r49 ++ r50 ++
    r51 ++ r52 ++ r53 ++ r54 ++ r55 ++ r56 ++ r57 ++ r58 ++ r59 ++ r60 ++ r61 ++ r62 ++ r63 ++ r63q ++ r64 ++ r65 ++ r66 ++ r67 ++ r68 ++ r69 ++ r70 ++
    r71 ++ r72 ++ r73 ++ r74 ++ r75 ++ r76 ++ r77 ++ r78 ++ r79 ++ r80 ++ r81 ++ r82 ++ r83 ++ r84 ++ r85 ++ r86 ++ r87 ++ r88 ++ r89 ++ r90 ++
    r91 ++ r92 ++ r93 ++ r94 ++ r95 ++ r96 ++ r97 ++ r98 ++ r99 ++ r100 ++ r101 ++ r102 ++ r103 ++ r104 ++ r105 ++ r106 ++ r107 ++ r108 ++ r109 ++
    r110 ++ r111 ++ r112 ++ r113 ++ r114 ++ r115 ++ r116 ++ r117 ++ r118 ++ r119 ++ r120 ++ r121 ++ r122)) := by
  unfold code_wm_run
  rw [← upTo]
  simp only [code, ← List.append_assoc]

/-- The arm stands in the machine's text. -/
theorem infix_code {k : Nat} (hk : XInfixAt code_wm_run k) : ∃ k', XInfixAt code k' := by
  rw [code_split] at hk
  exact ⟨_, hk.append_right.append_left⟩

/-- **The application's arm.** -/
theorem arm_app {k : Nat} (hk : XInfixAt code_wm_run k) (keeps : StepKeeps L (runP K C n y)) (falls : StepFalls L (runP K C n y)) (hend : EndsAt t R post)
    (hC : ForceInst C lr) (hlr : LrOK (LvS y.fe) (lr y.fe)) {ni : Nat} (hinst : (instC GdS LvS lr (KView.withEnv W) wm ni).Meets 0 (Kraken.Labels.label! "wm_inst"))
    (hni : ∀ r : BitVec 64, r.toNat ≤ ni) (f x : Handle) (g : G W) :
    (ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Region post (.arm false (.app f x) g) := by
  intro s hpre m hmem
  obtain ⟨h, hv, -⟩ := hpre
  obtain ⟨k', hk'⟩ := infix_code hk
  exact (cuts L hs K C wm n y R ra t b M (wmMeas g.σ.store g.φ .disp g.s - 1)).runs_label
    (post := (ConLecheX86.F2.Prove.Head.cuts L hs K C wm n y R ra t b M).Tgt post (wmMeas g.σ.store g.φ .disp g.s - 1))
    (fun c => match c with
      | .app g f x => r_app hk' g f x
      | .appL g f x => r_appL hk' keeps falls g f x
      | .opn g f x => r_opn hk' keeps falls g f x
      | .rcd g f x => r_rcd hk' keeps falls g f x
      | .full g f x => r_full hk' keeps falls hend hC hlr hinst hni g f x
      | .next g => r_next hk' g
      | .dispC g v => r_dispC hk' keeps falls g v) (.app g f x) (l := "wm_run__app") rfl (s := { s with dmem := m })
    ⟨h.regs (.inl rfl) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl, by omega, hv⟩ hmem

end

end ConLecheX86.F2.Prove.Head.ArmApp
