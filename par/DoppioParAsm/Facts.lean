import ConLecheX86.F2.Compose.Supply.CallsXFacts
import DoppioParAsm.CounterFold

/-!
# `env_facts_ok` behind a recorded declaration

The contract of `env_facts_ok` speaks of the step that led to the state (`FArgs`: the check by kind gave it). The release's
bridge (`factsC_of_factsOkCM`) does not use that part, so the routine meets the contract whatever the step did.
The proof is the release's, with `rec` for the check by kind.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Kept
open ConLecheX86.Prove.Store (StoreImg2 StoreImgOK2)
open ConLecheX86.Prove.Env (EnvImg EnvCells EnvAcc EnvGeom tableOfK)
open ConLecheX86.F2.Prove.Env (EnvRep)
open ConLecheX86.F2.Prove.F9.IfaceWhole (St St.rs fvW Outer DG GrowsW NewAtW IfaceWholeLaws IfaceWholeLawsR)
open ConLecheX86.Prove.F1.Decl (DeclCells DeclRd)
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Compose (HostOf)
open ConLecheX86.Prove.F9.Decl (Iface factsC StackCells)

open ConLecheX86.F2.Compose.Supply.CallsXFacts
open ConLecheX86.F2.Prove.F9.IfaceWholeM (ifaceWholeR)

namespace Doppio.Par

/-- **`env_facts_ok` for any step in the place of the check by kind.** -/
theorem factsC_rec [XHost] {L2 : Lim2} (O : Outer L2) (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap)
    {rd : ConLecheX86.Model.Parse.LineReader} {room : ConLecheX86.Model.Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB)
    (rec : DeclH → WM (St L2) Unit) (hb : BasisStable (ifaceWholeR M O L) rec) {e : Int64}
    (h : ConLecheX86.F2.Prove.Env.FactsOk.factsOkC.Meets 0 e)
    (hdec : ∀ (σ : St L2) (g : DG O),
      ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w (St.rs σ) →
        (σ.env.decode (St.rs σ).store).isSome)
    (hwk : ∀ (σ : St L2) (g : DG O),
      ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW σ) g.w (St.rs σ) →
        WkOK (St.rs σ).store σ.wk) :
    (factsC (recI (ifaceWholeR M O L) rec hb)).Meets 0 e := by
  refine Contract.Meets.refine h ?_
  intro y0 t m R hargs hacc hm
  let y : ConLecheX86.Prove.F9.Decl.FArgs (ifaceWholeR M O L) :=
    ⟨y0.S, y0.B, y0.d, y0.σ0, y0.g0, y0.σ, y0.g, y0.r, y0.lo⟩
  have hpre : ∀ s, (factsC (recI (ifaceWholeR M O L) rec hb)).pre y0 s =
      (factsC (ifaceWholeR M O L)).pre y s := fun _ => rfl
  have hpw : ConLecheX86.F2.Prove.F9.IfaceWholeM.PureW O M y.S y.B y.σ y.g :=
    pure_of_satM O M L y t.noMem (hpre t.noMem ▸ hm)
  obtain ⟨hrep, hwacc, _hphi, hhs, -⟩ := hpw
  obtain ⟨h14, h15, hrdi, _hkind, hgr, _hlo, _hroom, hinv⟩ := hargs
  have hinv' : ConLecheX86.F2.Prove.F9.IfaceWholeM.InvW O M y.σ0 y.g0 := hinv
  obtain ⟨⟨hAcc, _hdacc⟩, _hstk⟩ := hacc
  have hgr' : GrowsW O y.σ0 y.g0 y.σ y.g := hgr
  obtain ⟨_hext, hpfx, hwkeq, _hpins, hgeom, _⟩ := hgr'
  have hrep' : ConLecheX86.F2.Prove.View.WholeM.WholeRep M L2 (fvW y.σ) (y.g : DG O).w (St.rs y.σ) := hrep
  obtain ⟨himg, _htv, henv, hhok, _hkept⟩ := hrep'
  refine ⟨ghostM O M L y, frameM O M L y t.noMem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [hpre, pre_eqM]; exact entails_refl _
  ·
    refine ⟨h14, h15, ?_, ?_⟩
    · show t.regs.rdi.toBitVec = (y.g : DG O).w.env.eb +
        BitVec.ofNat 64 (8 * ConLecheX86.Prove.Env.FactsOk.startOf (y.g : DG O).w.env
          (y.σ0 : St L2).env.consts.size)
      rw [hrdi, start_of_new_env O hgr (hinv'.1.2.2.1.rep), hgeom.1]
      rfl
    · refine ⟨himg, ?_, ?_, tabs0_of_reps_env O hgr (hinv'.1.2.2.1.rep),
        hdec y.σ y.g hrep, ?_, ?_, ?_⟩
      · have hr := henv.rep
        show EnvRep (St.rs y.σ).store (EnvV.ofT (y.σ : St L2).env (y.σ0 : St L2).wk) (y.g : DG O).w.img
          (y.g : DG O).w.env
        rw [← hwkeq]; exact hr
      · show (y.σ0 : St L2).env.consts.size ≤ (y.σ : St L2).env.consts.size
        have := hpfx.length_le
        simpa using this
      · show WkOK (St.rs y.σ).store (y.σ0 : St L2).wk
        rw [← hwkeq]; exact hwk y.σ y.g hrep
      · intro k
        show ((y.g : DG O).w.hs.getD k.idx 0#32).toNat = (y.σ0 : St L2).wk.get k
        rw [← hwkeq]; exact (hhok.wk k).2
      · show 45 ≤ (y.g : DG O).w.hs.length
        have := (hhok.wk .boolFalseName).1
        exact this
  ·
    obtain ⟨hsa, _, hea, _⟩ := hwacc hAcc
    refine ⟨hsa, hea, ?_⟩
    show RdOK (y.S + 8192#64) (4 * (y.g : DG O).w.hs.length)
    exact hAcc.1.1.sub 8192 _ hhs
  ·
    intro s
    show ConLecheX86.F2.Prove.Env.FactsOk.Mem (ghostM O M L y) ∗ frameM O M L y t.noMem ⊢
      (factsC (recI (ifaceWholeR M O L) rec hb)).pre y0 t.noMem
    rw [hpre, pre_eqM]; exact entails_refl _
  ·
    intro s hres hne
    show Kept.factsOkH (St.rs y.σ).store (y.σ0 : St L2).env (y.σ : St L2).env (y.σ0 : St L2).wk = true
    have hres' : s.regs.rax.toBitVec.toNat =
      (Kept.factsOkH (St.rs y.σ).store (y.σ0 : St L2).env (y.σ : St L2).env
        (y.σ0 : St L2).wk).toNat := hres
    cases hb : Kept.factsOkH (St.rs y.σ).store (y.σ0 : St L2).env (y.σ : St L2).env (y.σ0 : St L2).wk with
    | true => rfl
    | false =>
      exfalso; apply hne
      rw [hb] at hres'
      have h0 : s.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hres')
      rw [h0]; rfl
  ·
    intro _ _ he
    exact he.elim

end Doppio.Par

#print axioms Doppio.Par.factsC_rec
