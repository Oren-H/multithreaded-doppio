import ConLecheX86.F2.Prove.F11.DreadReadAux
import ConLecheX86.F2.Prove.F11.DreadReadRNone
import ConLecheX86.F2.Prove.F11.ClassOfMotiveVar
import ConLecheX86.F2.Prove.F11.Code.IbClassRead
import ConLecheX86.F2.Prove.F11.Code.IbClassReadMinor
import ConLecheX86.F2.Prove.F11.DreadCallees
import ConLecheX86.F2.Prove.F11.DreadRead
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7
open ConLecheX86.Prove.F9 (pointsToWords32RO)
open ConLecheX86.Prove.F11.G4T.MinorSlot (u32s)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ConLecheX86.F2.Prove.F11.Dread.ReadProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Dread

open ConLecheX86.F2.Prove.F11.Dread.ReadModel
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dread
open ConLecheX86.F2.Prove.F11.Code.IbClassRead (code)

variable (T : TierI) [XHost]

theorem en_pre_eq (nd : Nat) (x : IArgs T ReadArgs) (t : MachineData) :
    (readC T nd).pre x t = (KCells T.V x.S x.B x.x ∗ KnotWords x.S x.lim x.φ false ∗
      IbRoom x.S x.rb x.rt x.rl ∗ XC x.a ∗ memRegion x.lo (t.regs.rsp.toBitVec.toNat - x.lo.toNat)) :=
  rfl

/-- The first opener's new bytes are one region of the room. -/
theorem en_open_region {rt rt' : BitVec 64} {n : Nat} {fvs : List Handle}
    (h1 : rt'.toNat = rt.toNat + round8 (4 * n)) (hl : fvs.length = n) :
    IbList rt (u32s fvs) ∗ memRegion (rt + BitVec.ofNat 64 (4 * n)) (round8 (4 * n) - 4 * n) ⊢
      memRegion rt (rt'.toNat - rt.toNat) := by
  have hr := le_round8 (4 * n)
  have hlt := rt'.isLt
  have e : rt'.toNat - rt.toNat = 4 * n + (round8 (4 * n) - 4 * n) := by lia
  rw [e]
  refine SepProp.entails_trans (sepConj_mono_left ?_) (region_join rt _ (4 * n) _ ?_ (by lia))
  · have := words32_region rt (u32s fvs) (by simp only [u32s, List.length_map]; lia)
    simp only [u32s, List.length_map, hl] at this
    exact this
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia

theorem en_end_any {m : DataMem} {P R X : SepProp} (hm : m ⊨ P) (he : P ⊢ R ∗ X) : m ⊨ anyHeap ∗ R :=
  SepProp.Satisfies.mono (SepProp.entails_trans he (by
    rw [sepConj_comm]; exact sepConj_mono_left (entails_anyHeap _))) hm

/-- A live node is not the handle 0 (CtorResid's `live_facts`). -/
theorem en_live_ne0 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hl : LiveE st h) :
    h ≠ 0 := by
  obtain ⟨e, hv⟩ := Option.isSome_iff_exists.1 hl
  have hn := ConLecheX86.Link.node?_of_viewE hv
  simp only [Store.node?, Option.map_eq_some_iff] at hn
  obtain ⟨ent, he, hnode⟩ := hn
  have hs := hok.wf.span h ent he
  rintro rfl
  exact absurd hs.1 (by decide)

theorem en_zx {w : BitVec 32} {n : Nat} (h : w.toNat = n) : (BitVec.setWidth 64 w).toNat = n := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans (BitVec.isLt _) (by decide))]; exact h

theorem en_mono_front {m : DataMem} {A B P Q : SepProp} (hab : A ⊢ B) (hm : m ⊨ P) (hp : P ⊢ A ∗ Q) :
    m ⊨ B ∗ Q :=
  SepProp.Satisfies.mono (SepProp.entails_trans hp (sepConj_mono_left hab)) hm

set_option maxHeartbeats 8000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) {no nd : Nat} (hno : no + 112 ≤ nd)
    (hop : (openPisC T no).Meets 0 (Kraken.Labels.label! "ib_open_pis"))
    (x : IArgs T ReadArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts T nd x R ra t).Region ((readC T nd).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨h14, h15, hregs, hrep, hφ, hlim, hneed, hroom⟩, hrb⟩, hacc,
    ⟨⟨-, -, hregsT, -⟩, -⟩⟩ := hpre
  obtain ⟨hka, hra, hxa, harea⟩ := id hacc
  obtain ⟨hdi, hsi, hhl, hK, hNR, hNP, hMS, hRS, hlive⟩ := id hregs
  obtain ⟨hbx0, hbp0, h120, h130, h140, h150⟩ := id hsaved
  have hneed' : x.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat := hneed
  have hsp' : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec := by rw [hsp]
  have hfix : Fix T nd x t := ⟨by rw [← h140]; exact h14, by rw [← h150]; exact h15, hregsT, hφ, hlim,
    hsp' ▸ hneed', hroom, hrb, hra, hxa, hsp' ▸ harea, hsp' ▸ hal⟩
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 104) (by lia)
  have hxa1 : RdOK s.regs.rdi.toBitVec 72 := by
    have := hxa.1; rw [hhl] at this; rw [hdi]; exact this
  have hhl9 : x.a.hdr.length = 9 := hhl
  have hr944 : RdOK (s.regs.r14.toBitVec + 944#64) 8 := by rw [h14]; exact RdOK.of_wr hra.2.1
  have hNR' : (BitVec.setWidth 32 (x.a.hdr.getD 1 0#64)).toNat = x.a.p.recs.length := hNR
  have hNP' : (BitVec.setWidth 32 (x.a.hdr.getD 1 0#64 >>> 32)).toNat = x.a.p.nP := hNP
  have hb104 : (s.regs.rsp.toBitVec - 104#64).toNat = s.regs.rsp.toBitVec.toNat - 104 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [en_pre_eq, ← hsp', frameDown13 (by lia)]
  rw [← h14]
  simp only [IbRoom, XC]
  rw [← hdi]
  xnormt
  xstep 15
  case ht =>
    rename_i _ hz
    have hnil : x.a.p.recs = [] := by
      have := congrArg BitVec.toNat hz
      simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      rw [← List.length_eq_zero_iff, ← hNR']
      simp only [BitVec.toNat_setWidth]; lia
    xcut (.none x.σ x.x x.φ x.rt)
    · refine ⟨⟨?_, hdf, hkept, h140, h150, hfix⟩, ⟨hrep, ConLecheX86.F2.Prove.F11.IGeom.refl T _, hka, Store.Ext.refl _, Nat.le_refl _,
        fun _ _ _ => rfl, Nat.le_refl _, hroom⟩, ?_⟩
      · show s.regs.rsp.toBitVec - 104#64 = t.regs.rsp.toBitVec - 104#64; rw [hsp']
      · show @classReadF2 RState T.I x.a.p x.fe x.a.p.nP x.a.p.recs x.σ = _
        rw [hnil]; exact @classRead_nil RState T.I _ _ _ _
    · refine SepProp.Satisfies.mono (no_nMem_none T x t ra R x.x x.φ x.rt _) ?_
      simp only [NMem, Saved, IbRoom, XC, Nat.sub_self, memRegion_zero]
      rw [← hbx0, ← hbp0, ← h120, ← h130, ← h14, ← hdi]
      rw [hsi] at hm
      xnormt
      xsep hm
  rename_i _ hnz
  have hpos : 0 < x.a.p.recs.length := by
    rcases Nat.eq_zero_or_pos x.a.p.recs.length with h0 | h0
    · exfalso
      have e0 : BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.hdr.getD 1 0#64 >>> 0)) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        have := hNR'
        simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
        lia
      rw [e0] at hnz; simp at hnz
    · exact h0
  obtain ⟨rc0, rs, hrecs⟩ : ∃ rc0 rs, x.a.p.recs = rc0 :: rs := by
    cases h : x.a.p.recs with
    | nil => rw [h] at hpos; simp at hpos
    | cons a l => exact ⟨a, l, rfl⟩
  have hrsl := hRS.1
  obtain ⟨hty0, hmi0, hrp0⟩ := hRS.2 0 hpos
  have hrsR : RdOK (x.a.hdr.getD 8 0#64) 48 := by
    refine hxa.2.2.1.within ?_
    show (x.a.hdr.getD 8 0#64 - x.a.hdr.getD 8 0#64).toNat + 48 ≤ 8 * x.a.rs.length
    rw [BitVec.sub_self]; simp only [BitVec.toNat_ofNat]; lia
  have hrsl6 : 6 ≤ x.a.rs.length := by lia
  have hty0' : (BitVec.setWidth 32 (x.a.rs.getD 0 0#64 >>> 32)).toNat = rc0.cvR.type := by
    simp only [hrecs, List.getElem_cons_zero, Nat.mul_zero] at hty0; exact hty0
  have hrp0' : (BitVec.setWidth 32 (x.a.rs.getD 1 0#64 >>> 32)).toNat = rc0.rP := by
    simp only [hrecs, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add] at hrp0; exact hrp0
  have hlive0 : LiveE x.σ.store rc0.cvR.type := hlive rc0 (by rw [hrecs]; exact List.mem_cons_self ..)
  xrun hk
  xcallI hop with (⟨x.S, x.B, x.fe, x.x, x.σ, x.φ, x.lo, x.lim, x.rb, x.rt, x.rl,
      ⟨x.a.p.nP, rc0.cvR.type, 0⟩⟩ : IArgs T OpenArgs) (frame := F1)
  case hmem =>
    simp only [IAt, IbRoom]
    rw [← h14]
    xent
  case h14 => exact h14
  case h15 => exact h15
  case hregs => exact ⟨en_zx hNP', en_zx hty0', rfl, hlive0⟩
  case hrep => exact hrep
  case htop => exact hφ
  case hlo => exact hlim
  case hneed => show x.lo.toNat + no + 8 ≤ (s.regs.rsp.toBitVec - 104#64).toNat; rw [hb104]; lia
  case hroom => exact hroom
  case hacc => exact hka
  case hracc => exact hra
  case hxacc => trivial
  case harea =>
    have := harea.below (n := 112) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 112 = s.regs.rsp.toBitVec - 104#64 - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  case hal => show (s.regs.rsp.toBitVec - 104#64).toNat % 16 = 0; rw [hb104]; lia
  case hdf => exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl ?_)
    unfold readC
    rw [ibWC_outcome]
    exact ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' h140 h150 hkept (en_end_any hm' (by xent))
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hm1 hres1 hrep1 hgeo1 hacc1 hext1 hφ1 hext1_pk hrt1 hroom1
    have hgeo1' : IGeom T x.x x1 := hgeo1
    rcases v with _ | ⟨fvs, body⟩
    · have hrax : s1.regs.rax.toBitVec.toNat = 0 := hres1
      have hm1' : @openPisAtFvarsFF2 RState T.I x.a.p.nP rc0.cvR.type 0 x.σ = .ok (none, σ1) := hm1
      simp only [IAt, openOut, emp_sepConj]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine wpS_pureL fun hrt1e => ?_
      subst hrt1e
      have h00 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simp [hrax])
      xrun hk
      · xcut (.none σ1 x1 φ1 x.rt)
        · refine ⟨⟨?_, by first | rfl | exact hdf, hkept, h140, h150, hfix⟩,
            ⟨hrep1, hgeo1', hacc1, hext1, hφ1, hext1_pk, Nat.le_refl _, hroom1⟩, ?_⟩
          · show s.regs.rsp.toBitVec - 104#64 = t.regs.rsp.toBitVec - 104#64; rw [hsp']
          · show @classReadF2 RState T.I x.a.p x.fe x.a.p.nP x.a.p.recs x.σ = _
            rw [hrecs]; exact @classRead_open_none RState T.I _ _ _ _ _ _ _ hm1'
        · refine SepProp.Satisfies.mono (no_nMem_none T x t ra R x1 φ1 x.rt _) ?_
          simp only [NMem, Saved, XC, Nat.sub_self, memRegion_zero]
          rw [← hbx0, ← hbp0, ← h120, ← h130]
          rw [hsi, hdi] at hm
          xnormt
          xsep hm
    · obtain ⟨hrax, hlv, hfv⟩ := hres1
      have hrax' : s1.regs.rax.toBitVec.toNat = body := hrax
      have hm1' : @openPisAtFvarsFF2 RState T.I x.a.p.nP rc0.cvR.type 0 x.σ = .ok (some (fvs, body), σ1) := hm1
      have hb0 : body ≠ 0 := en_live_ne0 hrep1.1 hlv
      have hb32 : body < 2 ^ 32 := ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1.1.wf2 hlv
      simp only [IAt, openOut, emp_sepConj]
      simp only [sepConj_assoc]
      simp only [sepConj_pure_left_comm]
      refine wpS_pureL fun ⟨hdx1, hfl, hrt1e, hf32⟩ => ?_
      have hA := en_zx hrp0'
      have hB := en_zx hNP'
      xrun hk
      · rename_i _ hz1
        exfalso
        have := congrArg BitVec.toNat hz1
        rw [hrax'] at this
        exact hb0 (by simpa using this)
      · rename_i _ _ hge
        xcut (.n rc0 rs σ1 x1 φ1 rt1 fvs body)
        · refine ⟨⟨?_, by first | rfl | exact hdf, hkept, h140, h150, hfix⟩,
            ⟨hrep1, hgeo1', hacc1, hext1, hφ1, hext1_pk, hrt1, hroom1⟩, hrecs, hdi, ?_, hrax', hlv, hm1', hrt1e⟩
          · show s.regs.rsp.toBitVec - 104#64 = t.regs.rsp.toBitVec - 104#64; rw [hsp']
          · simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hge
            show (BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.rs.getD 1 0#64 >>> 32)) -
              BitVec.setWidth 64 (BitVec.setWidth 32 (x.a.hdr.getD 1 0#64 >>> 32))).toNat = rc0.rP - x.a.p.nP
            rw [BitVec.toNat_sub]; lia
        · have hm2 := en_mono_front (en_open_region hrt1e hfl) hm (by xent)
          simp only [NMem, Saved, XC]
          rw [← hbx0, ← hbp0, ← h120, ← h130]
          rw [hsi, hdi] at hm2
          xnormt
          xsep hm2
      · rename_i _ _ hlt _
        xcut (.n rc0 rs σ1 x1 φ1 rt1 fvs body)
        · refine ⟨⟨?_, by first | rfl | exact hdf, hkept, h140, h150, hfix⟩,
            ⟨hrep1, hgeo1', hacc1, hext1, hφ1, hext1_pk, hrt1, hroom1⟩, hrecs, hdi, ?_, hrax', hlv, hm1', hrt1e⟩
          · show s.regs.rsp.toBitVec - 104#64 = t.regs.rsp.toBitVec - 104#64; rw [hsp']
          · simp only [BitVec.ult, decide_eq_true_eq] at hlt
            show (0#64).toNat = rc0.rP - x.a.p.nP
            simp only [BitVec.toNat_ofNat]; lia
        · have hm2 := en_mono_front (en_open_region hrt1e hfl) hm (by xent)
          simp only [NMem, Saved, XC]
          rw [← hbx0, ← hbp0, ← h120, ← h130]
          rw [hsi, hdi] at hm2
          xnormt
          xsep hm2

end ConLecheX86.F2.Prove.F11.Dread.ReadProof
