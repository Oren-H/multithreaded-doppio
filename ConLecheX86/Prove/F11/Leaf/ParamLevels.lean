import ConLecheX86.Prove.F11.LeafForm
import AsmRead
import ConLecheX86.Prove.F11.StreamRO
import ConLecheX86.Prove.F11.WalkArena
import ConLecheX86.Prove.F7.KArm
import ConLecheX86.Prove.F7.KOut
import ConLecheX86.Prove.F7.KFacts
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.F7 ConLecheX86.Prove.F11
open ConLecheX86.Prove.F11.Leaf

namespace ConLecheX86.Prove.F11.Leaf.ParamLevels

/-! ## The model's side -/

section Model

variable {σ : Type} [IndCtx σ]

theorem go_nil : (paramLevels.go ([] : List Handle) : AM σ (List Handle)) = pure [] := rfl

theorem go_cons (n : Handle) (ns : List Handle) :
    (paramLevels.go (n :: ns) : AM σ (List Handle)) = (do
      let u ← internLNode (.param n)
      let rest ← paramLevels.go ns
      pure (u :: rest)) := rfl

theorem paramLevels_eq (lps : List Handle) :
    (paramLevels lps : AM σ Handle) = (paramLevels.go lps >>= fun l => internLsNode l) := rfl

/-- The rest of the model's walk after the handles `us` are made: the walk of the names `lps` left. -/
def restRun (lps us : List Handle) : AM σ (List Handle) := do
  let rest ← paramLevels.go lps
  pure (us ++ rest)

theorem restRun_step {n : Handle} {ns us : List Handle} {s s' : σ} {u : Handle}
    (h : (internLNode (.param n) : AM σ Handle) s = .ok (u, s')) :
    (restRun (n :: ns) us : AM σ (List Handle)) s = (restRun ns (us ++ [u]) : AM σ (List Handle)) s' := by
  have e : (restRun (n :: ns) us : AM σ (List Handle)) =
      (internLNode (.param n) >>= fun u => (restRun ns (us ++ [u]) : AM σ (List Handle))) := by
    simp only [restRun, go_cons, bind_assoc, pure_bind, List.append_assoc, List.singleton_append]
  rw [e]
  show (do let p ← (internLNode (.param n) : AM σ Handle) s; (restRun ns (us ++ [p.1]) : AM σ _) p.2) = _
  rw [h]; rfl

theorem paramLevels_ok {lps us : List Handle} {s s1 s2 : σ} {v : Handle}
    (h1 : (paramLevels.go lps : AM σ (List Handle)) s = .ok (us, s1))
    (h2 : (internLsNode us : AM σ Handle) s1 = .ok (v, s2)) : (paramLevels lps : AM σ Handle) s = .ok (v, s2) := by
  rw [paramLevels_eq]
  show (do let p ← (paramLevels.go lps : AM σ (List Handle)) s; (internLsNode p.1 : AM σ Handle) p.2) = _
  rw [h1]; exact h2

theorem restRun_nil (us : List Handle) (s : σ) : (restRun [] us : AM σ (List Handle)) s = .ok (us, s) := by
  simp only [restRun, go_nil, pure_bind, List.append_nil]; rfl

end Model

/-! ## Memory -/

/-- The buffer's size: `k` u32 rounded up to 16 bytes. -/
def bufOf (k : Nat) : Nat := (4 * k + 15) / 16 * 16

/-! ## The cuts -/

variable [XHost] (T : TierI)

section Regions

variable (nd : Nat)

inductive Cut (V : KView) where
  | entry
  | loop (σm : RState) (xm : KImg V) (φm : Nat) (us : List Handle) (lw : List (BitVec 64))

def cuts (x : KArgs T.V PLvA) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts (Cut T.V) where
  lab | .entry => "ib_param_levels" | .loop .. => "ib_param_levels__loop"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (paramLevelsG T nd).args x s ∧ (paramLevelsG T nd).acc x s
    | .loop σm xm φm us lw => fun s =>
        s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.regs.rbp = t.regs.rbp ∧ s.df = false ∧ Kept t s ∧
        t.regs.r14.toBitVec = x.S ∧ t.regs.r15.toBitVec = x.B ∧
        s.regs.rbx.toBitVec = x.a.L ∧ s.regs.r12.toBitVec = BitVec.ofNat 64 x.a.lps.length ∧
        s.regs.r13.toBitVec = BitVec.ofNat 64 us.length ∧ us.length ≤ x.a.lps.length ∧ x.a.lps.length < 2 ^ 32 ∧
        s.regs.rsp.toBitVec.toNat + bufOf x.a.lps.length + 24 = t.regs.rsp.toBitVec.toNat ∧
        x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat ∧ t.regs.rsp.toBitVec.toNat % 16 = 8 ∧
        x.lo.toNat + cStackSlack ≤ x.lim.toNat ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
        KAcc T.V x.S x.B x.x ∧ ROAcc x.a.R ∧ InRO x.a.R x.a.L lw ∧ LpsAt x.a.lps lw ∧ x.φ ≤ fuelTop ∧
        (@paramLevels.go RState T.I x.a.lps) x.σ = (@restRun RState T.I (x.a.lps.drop us.length) us) σm ∧
        KRep T.V x.fe xm σm ∧ KGeom T.V x.x xm ∧ x.σ.store.Ext σm.store ∧ φm ≤ x.φ ∧
        (∀ h ∈ us, LiveL σm.store h) ∧ (∀ n ∈ x.a.lps, LiveNm x.σ.store n)
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        ((KCells T.V x.S x.B x.x ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 x.φ) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ ROCells x.a.R ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
    | .loop _ xm φm us lw => fun s => SepProp.Satisfies (
        ((t.regs.rsp.toBitVec - 24#64) ↦₆₄ t.regs.r13.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
        ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        IbList s.regs.rsp.toBitVec (u32s us) ∗
        memRegion (s.regs.rsp.toBitVec + BitVec.ofNat 64 (4 * us.length)) (bufOf x.a.lps.length - 4 * us.length) ∗
        (s.regs.rbx.toBitVec ↦₆₄ᵣ* lw) ∗
        ((KCells T.V x.S x.B xm ∗ (((x.S + 56#64) ↦₆₄ x.lim) ∗ ((x.S + 64#64) ↦₆₄ BitVec.ofNat 64 φm) ∗
          ((x.S + 1240#64) ↦₆₄ BitVec.ofNat 64 x.e.toNat)) ∗ ROCells x.a.R ∗
          memRegion x.lo (s.regs.rsp.toBitVec.toNat - x.lo.toNat)) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop _ _ _ us _ => fun _ => x.a.lps.length - us.length

end Regions

end ConLecheX86.Prove.F11.Leaf.ParamLevels
