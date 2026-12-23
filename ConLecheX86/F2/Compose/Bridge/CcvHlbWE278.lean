import ConLecheX86.F2.Prove.F11.CcvBridgeE
import ConLecheX86.Compose.Bridge.CcvHlb278
import ConLecheX86.Compose.Bridge.RefineRes
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Hand.F2.Compose.Bridge.CcvHlb278R
import ConLecheX86.Hand.F2.Prove.F11.CcvBridgeR

open Kraken.X64

set_option autoImplicit false

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (fuelTop KnotWords cStackSlack FuelCell TowerCell LimitCell)
open ConLecheX86.Prove.F11 (IbRoom IbRoomOK IbRoomAcc CcvD)
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F11
open ConLecheX86.F2.Prove.F9.Arms (CcvI)
open ConLecheX86.F2.Prove.F5
open ConLecheX86.F2.Compose.Bridge.CcvHlb278 (rdOfR lbvOfR restWLcR pre_eqLR gBackR post_cellsLR q_backR grows_backR)
open ConLecheX86.Compose.Bridge.CcvHlb278 (pure_of_sat resZ_of_toNat)

namespace ConLecheX86.F2.Compose.Bridge.CcvHlbWE278
variable [XHost] (T : TierI) (K : ColdI T.core)
  (hlb : Store → Handle → Bool) (hf : CcvFactsR T K hlb) (cap : Nat)

/-- **The entry ghost at `toCcvE` as the ghost at `toCcv`.** `toCcvE` is `toCcv` with `Grows` and the proof
fields replaced, so `C`, `D` and `G` are the same fields and the two `WArgs` records have
the same components. Repacking once is cheaper than copying every helper whose type names the instance. -/
def toW {α : Type} (a : CcvI.WArgs (T.toCcvE K hlb hf cap) α) : CcvI.WArgs (T.toCcvR K hlb hf cap) α :=
  ⟨a.S, a.B, a.d, a.σ, a.g, a.lo, a.a⟩

theorem hlbWE_of_readC (L : HasLooseBVar.LbvView T.V)
    (hhlb : ∀ (st : Store) (e : Handle) (b : Bool),
      looseBVarInS st 4294967295 e 0 = some b → hlb st e = b)
    (hc : Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in")) :
    ((T.toCcvE K hlb hf cap).hlbW).Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") := by
  refine ConLecheX86.Compose.Bridge.RefineRes.meets_refine_res hc ?_
  intro a t m R hargs hacc hsat
  obtain ⟨h14, h15, ⟨hdi, hsi, hdx, hlive⟩, hlo, -⟩ := hargs
  obtain ⟨-, harea⟩ := hacc
  have hsat' : m ⊨ (⌜CcvQ T a.S a.B a.d a.σ.core a.g.1⌝ ∗ CcvCells T a.S a.B a.d a.g.1) ∗
      (memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat) ∗ R) := by
    rw [← sepConj_assoc]
    exact hsat
  have hq : CcvQ T a.S a.B a.d a.σ.core a.g.1 := pure_of_sat hsat'
  have hkok : T.V.keptOK a.g.1.fe a.g.1.x.img a.g.1.x.kept a.σ.core := hq.1.2.2.2.2
  obtain ⟨hlen, hwrap, hliok⟩ := L.ok hkok
  have hpe0 : ((T.toCcvR K hlb hf cap).hlbW).pre (toW T K hlb hf cap a) t.noMem
      = (Read.LbvCells (lbvOfR T K hlb hf cap L (toW T K hlb hf cap a)) t.noMem ∗
        (⌜CcvQ T a.S a.B a.d a.σ.core a.g.1⌝ ∗ restWLcR T K hlb hf cap L (toW T K hlb hf cap a))) :=
    pre_eqLR T K hlb hf cap L _ _ (toW T K hlb hf cap a) t.noMem h14 h15
  have hpe : ((T.toCcvE K hlb hf cap).hlbW).pre a t.noMem
      = (Read.LbvCells (lbvOfR T K hlb hf cap L (toW T K hlb hf cap a)) t.noMem ∗
        (⌜CcvQ T a.S a.B a.d a.σ.core a.g.1⌝ ∗ restWLcR T K hlb hf cap L (toW T K hlb hf cap a))) := hpe0
  refine ⟨lbvOfR T K hlb hf cap L (toW T K hlb hf cap a),
    ⌜CcvQ T a.S a.B a.d a.σ.core a.g.1⌝ ∗ restWLcR T K hlb hf cap L (toW T K hlb hf cap a),
    Entails.of_eq hpe, ?_, ?_, ?_, fun _ _ => trivial, fun _ _ h => h⟩
  · refine ⟨hq.1.1, ?_, hlen, hwrap, hliok, ?_⟩
    · show a.lo.toNat + 64 ≤ a.g.1.lim.toNat
      have : a.lo.toNat + cStackSlack ≤ a.g.1.lim.toNat := hlo
      simp only [cStackSlack] at this
      omega
    · show (a.σ.core.store.decodeE t.noMem.regs.rdx.toBitVec.toNat).isSome = true
      rw [show t.noMem.regs.rdx.toBitVec.toNat = a.a from hdx]
      exact hlive.2
  · refine ⟨?_, ?_, harea, ?_⟩
    · show RdOK t.noMem.regs.r15.toBitVec (4 * a.g.1.x.img.us.length)
      rw [show t.noMem.regs.r15.toBitVec = a.B from h15]
      exact RdOK.of_wr hq.2.1.1.2.1
    · show RdOK (t.noMem.regs.r14.toBitVec + 56#64) 8
      rw [show t.noMem.regs.r14.toBitVec = a.S from h14]
      exact RdOK.of_wr (hq.2.1.1.1.sub 56 8 (by omega))
    · show (L.lbvI a.g.1.x.kept).acc t.noMem.regs.r14.toBitVec
      rw [show t.noMem.regs.r14.toBitVec = a.S from h14]
      exact L.acc hq.2.1.2.2.2.2
  · intro s hres
    obtain ⟨b, hb, hrax⟩ := hres
    have hsiN : t.noMem.regs.rsi.toBitVec.toNat = 4294967295 := by rw [hsi]; rfl
    have hdiN : t.noMem.regs.rdi.toBitVec.toNat = 0 := by rw [hdi]; rfl
    have hwalk : looseBVarInS a.σ.core.store 4294967295 a.a 0 = some b := by
      simp only [toW, lbvOfR, rdOfR, hsiN, hdiN, hdx] at hb
      simpa using hb
    have hv : hlb a.σ.core.store a.a = b := hhlb _ _ _ hwalk
    intro mm hp
    simp only [Read.hasLooseBVarInC, Read.lbvReadC, lbvOfR, sepExists_sepConj] at hp
    obtain ⟨ws', hp1⟩ := hp
    dsimp only at hp1
    rw [sepConj_assoc, pure_sepConj] at hp1
    obtain ⟨⟨hws', hwok⟩, hp2⟩ := hp1
    obtain ⟨k', hk', hgk, hlbv, hkr⟩ := L.back ws' hkok hws' hwok
    rw [show t.regs.r14.toBitVec = (toW T K hlb hf cap a).S from h14, sepConj_pure_left_comm,
      pure_sepConj] at hp2
    obtain ⟨-, hp3⟩ := hp2
    rw [post_cellsLR T K hlb hf cap L (toW T K hlb hf cap a) t.noMem k' ws' hlbv hkr h14 h15] at hp3
    have hW : ((⌜CcvQ T a.S a.B a.d a.σ.core (gBackR T K hlb hf cap (toW T K hlb hf cap a) k').1⌝ ∗
        CcvCells T a.S a.B a.d (gBackR T K hlb hf cap (toW T K hlb hf cap a) k').1) ∗
          memRegion a.lo (t.noMem.regs.rsp.toBitVec.toNat - a.lo.toNat)).holds mm := by
      rw [sepConj_assoc]
      exact pure_intro (q_backR T K hlb hf cap (toW T K hlb hf cap a) k' hq hk' hgk) mm hp3
    exact ⟨b, (a.σ, gBackR T K hlb hf cap (toW T K hlb hf cap a) k'), (pure_intro
      ⟨by rw [← hv]; rfl, resZ_of_toNat hrax,
        ⟨grows_backR T K hlb hf cap (toW T K hlb hf cap a) k' hgk, rfl⟩⟩) mm hW⟩

end ConLecheX86.F2.Compose.Bridge.CcvHlbWE278
