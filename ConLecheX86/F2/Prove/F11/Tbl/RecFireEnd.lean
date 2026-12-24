import ConLecheX86.F2.Prove.F11.Tbl.RecFireCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
import ConLecheX86.F2.Prove.F11.Tbl.RecFireModel
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)

namespace ConLecheX86.F2.Prove.F11.Tbl.RecFire
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl ConLecheX86.Prove.F11.Tbl.RecFire

open ConLecheX86.F2.Prove.F11.Tbl.RecFireCode (code)

variable [XHost] (T : TierI)

omit [XHost] in
theorem push_weak {a1 a2 a3 a4 a5 v1 v2 v3 v4 v5 : BitVec 64} :
    ((a1 ↦₆₄ v1) ∗ (a2 ↦₆₄ v2) ∗ (a3 ↦₆₄ v3) ∗ (a4 ↦₆₄ v4) ∗ (a5 ↦₆₄ v5)) ⊢
      memRegion a1 8 ∗ memRegion a2 8 ∗ memRegion a3 8 ∗ memRegion a4 8 ∗ memRegion a5 8 :=
  sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _) (pointsTo64_memRegion _ _))))

/-- **The return**, from the memory every exit after the prologue leaves (the pushed words popped, the locals
bytes, the room's part `O` for the post's `rfOut`). -/
theorem fin_ret {nd : Nat} {a : IArgs T RfA} {R : SepProp} {ra : Int64} {t st : MachineData} {r : BitVec 64}
    (v : RecRuleFireH) (σ' : RState) (x' : KImg T.V) (φ' : Nat) (rt' : BitVec 64) {O : SepProp}
    (htsp : t.regs.rsp.toBitVec = r + 72#64) (hrsp : st.regs.rsp.toBitVec = r + 80#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : @recFireF2 RState T.I a.a.p a.a.rc a.σ = .ok (v, σ') ∧ (rfSig nd).res v σ' st.noMem ∧
      KRep T.V a.fe x' σ' ∧ IGeom T a.x x' ∧ KAcc T.V a.S a.B x' ∧ a.σ.store.Ext σ'.store ∧ φ' ≤ a.φ ∧ ConLecheX86.F2.Prove.F7.KPadsKept a.σ.store σ'.store a.x.img x'.img ∧
      a.rt.toNat ≤ rt'.toNat ∧ IbRoomOK a.rb rt' a.rl)
    (hlo : a.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat)
    (hO : O ⊢ rfOut a.a v st.noMem a.rt rt')
    (hm : st.dmem ⊨ ROCells a.a.R ∗ (((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
      ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
      ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec)) ∗ memRegion r 40 ∗ O ∗ KCells T.V a.S a.B x' ∗
      KnotWords a.S a.lim φ' false ∗ IbRoom a.S a.rb rt' a.rl ∗ memRegion a.lo (r.toNat - a.lo.toNat) ∗ R) :
    (recFireC T nd).Outcome 0 a R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.F2.Prove.F11.ibC.out_ret T v σ' x' φ' rt' ?_ hdf hsaved hkept hres ?_
  · rw [hrsp, htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  · show st.dmem ⊨ memRegion t.regs.rsp.toBitVec 8 ∗ ((KCells T.V a.S a.B x' ∗ KnotWords a.S a.lim φ' false ∗
      IbRoom a.S a.rb rt' a.rl ∗ ROCells a.a.R ∗ rfOut a.a v st.noMem a.rt rt' ∗
      memRegion a.lo (t.regs.rsp.toBitVec.toNat - a.lo.toNat)) ∗ R)
    have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono push_weak (sepConj_mono_right
      (sepConj_mono_left hO)))) hm
    rw [frame9 hlo, htsp]
    have e1 : r + 72#64 - 72#64 = r := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e2 : r + 72#64 - 32#64 = r + 40#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e3 : r + 72#64 - 24#64 = r + 48#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e4 : r + 72#64 - 16#64 = r + 56#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e5 : r + 72#64 - 8#64 = r + 64#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [e1, e2, e3, e4, e5]
    xsep hm2

set_option maxHeartbeats 4000000 in
theorem r_plain {k : Nat} (hk : XInfixAt code k) (nd : Nat) (a : IArgs T RfA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : PG T) :
    (cuts T nd a R ra t).Region ((recFireC T nd).Outcome 0 a R ra t) (.plain g) := by
  xenter hk
  obtain ⟨⟨htsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal⟩, ⟨hrep, hgeo, hka, hext, hφ, hext_pk, hrt,
    hroom⟩, hM⟩ := hpre
  obtain ⟨-, -, -, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, hRacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (80 + nd) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs72 : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 72) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 72#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 72) (by lia)
  rw [hts] at hsr hsw
  delta Saved Rest
  xrun hk
  xend
  refine fin_ret T .plain g.σ g.x g.φ g.rt (r := s.regs.rsp.toBitVec) htsp rfl hdf ⟨rfl, rfl, rfl, rfl, h14, h15⟩
    hkept ⟨hM, ⟨fun _ => rfl, fun _ _ h => nomatch h⟩, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom⟩ (by lia)
    (by simp only [rfOut]; exact entails_refl _) hm

end ConLecheX86.F2.Prove.F11.Tbl.RecFire
