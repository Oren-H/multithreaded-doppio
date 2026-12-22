import ConLecheX86.F2.Prove.F11.DgenREdSeams
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.DgenSpec
import ConLecheX86.F2.Prove.F11.DreadSpec
import ConLecheX86.F2.Prove.F11.FamForm
import ConLecheX86.F2.Prove.F11.G0.Contracts
import ConLecheX86.F2.Prove.F11.G2.EnvForms
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4.Calls
import ConLecheX86.F2.Prove.F11.G4.P0bCode
import ConLecheX86.F2.Prove.F11.G4.P0bSpec
import ConLecheX86.F2.Prove.F11.G4.P1Spec
import ConLecheX86.F2.Prove.F11.G4.P2Spec
import ConLecheX86.F2.Prove.F11.G4.P3Spec
import ConLecheX86.F2.Prove.F11.G4.P3SpecSF
import ConLecheX86.F2.Prove.F11.G4.P5Spec
import ConLecheX86.F2.Prove.F11.G4.P6Spec
import ConLecheX86.F2.Prove.F11.G4.P7Spec
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.G4T.ACallees
import ConLecheX86.F2.Prove.F11.G4T.ASpec
import ConLecheX86.F2.Prove.F11.G4T.FSpec
import ConLecheX86.F2.Prove.F11.G4T.KSpec
import ConLecheX86.F2.Prove.F11.G4T.NSpec
import ConLecheX86.F2.Prove.F11.InstPisWithC
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.Contracts
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.Nest.EFormMono
import ConLecheX86.F2.Prove.F11.Nest.EFormWeaken
import ConLecheX86.F2.Prove.F11.NestC
import ConLecheX86.F2.Prove.F11.NestN.Forms
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.StreamRecs
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.TierKeep
import ConLecheX86.F2.Prove.F11.TierKeepW
import ConLecheX86.F2.Prove.F11.TierLend
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F5.ReadC2
import ConLecheX86.F2.Prove.F7.EnvKView
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.Lvl.Zeroness
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.DgenREdD
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11

open_if_ns ConLecheX86.Prove.F11.Dgen
open ConLecheX86.F2.Prove.F11.Dgen.REd
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Dgen
open ConLecheX86.F2.Prove.F11.Code.IbGenRecCheck (code)
open ConLecheX86.Prove.F11.G4T.MinorSlot (RdRO RdFits RdCellsRO slotArrRO)
open ConLecheX86.Prove.Exit (GiveUp)

variable (T : TierI) [XHost]

/-! ## The slot words with slot 10 written -/

omit [XHost] in
theorem list11 (l : List (BitVec 64)) (h : l.length = 11) :
    l = [l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64, l.getD 4 0#64, l.getD 5 0#64, l.getD 6 0#64,
      l.getD 7 0#64, l.getD 8 0#64, l.getD 9 0#64, l.getD 10 0#64] := by
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ |
    ⟨w10, _ | ⟨w11, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢

omit [XHost] in
theorem set10 (l : List (BitVec 64)) (h : l.length = 11) (v : BitVec 64) :
    l.set 10 v = [l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64, l.getD 4 0#64, l.getD 5 0#64,
      l.getD 6 0#64, l.getD 7 0#64, l.getD 8 0#64, l.getD 9 0#64, v] := by
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, _ | ⟨w9, _ |
    ⟨w10, _ | ⟨w11, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢

omit [XHost] in
/-- Setting slot 10 keeps the length. -/
theorem set10_length (l : List (BitVec 64)) (h : l.length = 11) (v : BitVec 64) :
    (l.set 10 v).length = 11 := by rw [List.length_set]; exact h

omit [XHost] in
/-- Setting slot 10 keeps slot 9. -/
theorem set10_get9 (l : List (BitVec 64)) (h : l.length = 11) (v : BitVec 64) :
    (l.set 10 v).getD 9 0#64 = l.getD 9 0#64 := by
  rw [set10 l h v, list11 l h]; rfl

omit [XHost] in
/-- Slot 10 after the store. -/
theorem set10_get10 (l : List (BitVec 64)) (h : l.length = 11) (v : BitVec 64) :
    (l.set 10 v).getD 10 0#64 = v := by rw [set10 l h v]; rfl

/-! ## A callee's answer to the front -/

/-- **The `∃∗` and the pure part of a callee's `out`, read where `IAt` puts it** (the fourth factor, to the right
of the records lent back), without normalising the assertion: `simp` with `sepConj_assoc` and
`sepConj_pure_left_comm` on a thirty-factor frame is what made this module time out, and the factors here are
matched, not rewritten. -/
theorem out_front {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A1 A2 A3 A4 A5 : SepProp} {ψ : α → Prop} {Z : α → SepProp}
    (h : ∀ y, ψ y → wpS p Q E s (Satisfies (A1 ∗ A2 ∗ A3 ∗ (A4 ∗ Z y) ∗ A5))) :
    wpS p Q E s (Satisfies (A1 ∗ A2 ∗ A3 ∗ (A4 ∗ ∃∗ y, ⌜ψ y⌝ ∗ Z y) ∗ A5)) := by
  intro m hm
  refine wpS_sepExists (B := fun y => ⌜ψ y⌝ ∗ (A1 ∗ A2 ∗ A3 ∗ (A4 ∗ Z y) ∗ A5))
    (fun y => wpS_pure_front' fun hy => h y hy) m (Satisfies.mono ?_ hm)
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine sepExists_elim fun y => ?_
  refine entails_trans ?_ (sepExists_intro y)
  xent

/-! ## Segment D -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- **Segment D `[167-172]` of the region `ed`**: the overlay's length kept in slot 10 and the call of
`ib_class_fe_r`, ending at the seam E. -/
theorem stage_D {k : Nat} (hk : XInfixAt code k) (P : Ph T) (a : IArgs T GA) (R : SepProp) (ra : Int64)
    (t : MachineData) (g : G T) (z : List (List (BitVec 64))) (nd : Nds)
    (hfe : (ConLecheX86.F2.Prove.F11.G4.P3.ClassFeR.feRC T nd.fe).Meets 0 (Kraken.Labels.label! "ib_class_fe_r"))
    (L : LawsEd T P a nd) (sp : BitVec 64) (I : EdInv T P a t g nd L sp) (Q : MachineData → Prop)
    (hE : StageE T P a R ra t g z nd L sp Q) :
    StageD T P a R ra t g z nd L sp Q := by
  intro st fw e32 pre σ4 cvGs σ5 cw x2 φ2 rt1 rtR hD
  obtain ⟨hfwl, hfw9, he32, hrsp, hrbx, hrax, hr14, hr15, hdf, hkept, hpb, hplen, hp32, hrto, hlive, hglive,
    hcvg, hrep, hgeo, hacc, hext, hφ, hext_pk, hg64, hpre4, hr64, hcw8, hroom⟩ := hD
  have hS' : st.regs.r14.toBitVec = a.S := by rw [hr14]; exact I.hS
  have hB' : st.regs.r15.toBitVec = a.B := by rw [hr15]; exact I.hB
  have hroS : RdOK (a.S + 536#64) 8 := L.ovl_acc x2 hacc
  have hroS' : RdOK (st.regs.r14.toBitVec + 536#64) 8 := by rw [hS']; exact hroS
  obtain ⟨Qk, hKC⟩ := L.ovl_cell x2 σ5 hrep
  have hKC' : KCells T.V a.S a.B x2 =
      ((st.regs.r14.toBitVec + 536#64) ↦₆₄ BitVec.ofNat 64 a.fe.ovl.length) ∗ Qk := by
    rw [hS']; exact hKC
  have hfr := I.fr
  have hfw := I.fw
  have hNfe := L.need_fe
  have hneed := I.need
  have htn := I.tn
  have hrlt := t.regs.rsp.toBitVec.isLt
  simp only [memD, Code.IbGenRecCheck.b15, List.drop_succ_cons, List.drop_zero]
  subst hrsp
  rw [hKC']
  have hslots : (st.regs.rsp.toBitVec ↦₆₄* fw) = (st.regs.rsp.toBitVec ↦₆₄* [fw.getD 0 0#64,
      fw.getD 1 0#64, fw.getD 2 0#64, fw.getD 3 0#64, fw.getD 4 0#64, fw.getD 5 0#64, fw.getD 6 0#64,
      fw.getD 7 0#64, fw.getD 8 0#64, fw.getD 9 0#64, fw.getD 10 0#64]) := congrArg _ (list11 fw hfwl)
  rw [hslots]
  simp only [edSaved, pointsToWords64_cons, pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd,
    sepConj_emp]
  xrun hk
  have hcvl : cvGs.length = a.a.p.recs.length := (rto_len _ _ _ _ _ _ _ _ _ _ _ hrto).1
  have hmaj : ∀ m (h : m < a.a.p.recs.length), a.a.p.majorIdxAt m = (a.a.p.recs[m]).mI := by
    intro m h; simp only [BlockShape.majorIdxAt, List.getElem?_eq_getElem h]
  have hrp : ∀ m (h : m < a.a.p.recs.length), a.a.p.rulePrefixAt m = (a.a.p.recs[m]).rP := by
    intro m h; simp only [BlockShape.rulePrefixAt, List.getElem?_eq_getElem h]
  have hlps : ∀ j (hj : j < cvGs.length) (hj' : j < a.a.p.recs.length),
      (cvGs[j]).lps = (a.a.p.recs[j]).cvR.lps := L.rto_lps _ _ _ _ hext hglive hrto
  have hsubt : ∀ x y : BitVec 64, y.toNat ≤ x.toNat → (x - y).toNat = x.toNat - y.toNat := by
    intro x y h
    rw [BitVec.toNat_sub]
    have := x.isLt; have := y.isLt; omega
  have hrtle := I.rtle
  have hroom2 := hroom.le2
  have hrtR : a.rt.toNat ≤ rtR.toNat := by omega
  have hcvA : RdOK (rt1 + 64#64) (8 * cw.length) := by
    refine RdOK.within_wr I.racc.2.2.2 ?_
    rw [hsubt _ _ (by omega)]
    omega
  xcallIL (feOut_noRO nd.fe) hfe with
    (⟨a.S, a.B, a.fe, x2, σ5, φ2, a.lo, a.lim, a.rb, rtR, a.rl,
      ⟨a.a.pa, L.hdr, L.rs, rt1 + 64#64, cw, a.a.p, cvGs, a.a.rd.recCls, ⟨L.b.bb, [], 0⟩,
        (L.b.bb, L.b.bw) :: L.R, []⟩⟩ : IArgs T G4.P3.ClassFeR.Args)
    ((rt1 + 64#64) ↦₆₄* cw) ((rt1 + 64#64) ↦₆₄ᵣ* cw)
    ((a.a.pa ↦₆₄ᵣ* L.hdr) ∗ (shRecs L.hdr ↦₆₄ᵣ* L.rs) ∗ L.b.cells ∗ ROCells L.R) (frame := F)
  case hl => exact Lends.pointsToWords64 _ _
  case hx =>
    simp only [G4.P3.ClassFeR.sig, G4.P3.ClassFeR.cells, Blk.cells, ROCells, G2.WRCells,
      pointsToWords64RO_nil, sepConj_emp, emp_sepConj]
    xentU
  case hdup =>
    exact Lend.dup ((ROPlain.pointsToWords64RO _ _).sepConj ((ROPlain.pointsToWords64RO _ _).sepConj
      ((ROPlain.pointsToWords64RO _ _).sepConj (roPlain_ROCells _))))
  case hmem =>
    simp only [IAt, edXR, edXO, Blk.cells]
    rw [hKC']
    xent
  case h14 => exact hS'
  case h15 => exact hB'
  case hregs =>
    refine ⟨hrbx, hrax, L.hdr_len, ?_, ?_, ?_, hcvg.1, ⟨fun m hm => ⟨?_, ?_, (hcvg.2 m hm).1,
      (hcvg.2 m hm).2.1, ?_, hlive _ (List.getElem_mem _)⟩, Nat.le_refl 0⟩⟩
    · rw [L.shnr, hcvl]
    · rw [L.c3, hcvl]
    · rw [L.rscv.1, hcvl]
    · rw [hmaj m (hcvl ▸ hm)]; exact (L.rsmirp.2 m (hcvl ▸ hm)).1
    · rw [hrp m (hcvl ▸ hm)]; exact (L.rsmirp.2 m (hcvl ▸ hm)).2
    · refine Or.inr (Or.inl ?_)
      rw [(hcvg.2 m hm).2.2, hlps m hm (hcvl ▸ hm)]
      exact L.lps_in m (hcvl ▸ hm)
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ I.φtop
  case hlo => exact I.lolim
  case hneed => show a.lo.toNat + (nd.fe + 48) + 8 ≤ st.regs.rsp.toBitVec.toNat; omega
  case hroom => exact hroom
  case hacc => exact hacc
  case hracc => exact IbRoomAcc.mono I.racc hrtR hroom.le2
  case hxacc => exact ⟨I.paok, I.rsok, hcvA, RdOK.zero _, ⟨I.bok, I.Rok⟩, trivial⟩
  case harea => exact I.below
  case hal => exact I.al
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg ?_ ?_ hkept ?_))
    · exact hr14
    · exact hr15
    · exact end_any' hm' (by xent)
  case hret =>
    intro s' v σ' x' φ' rt' hm hres hrep' hgeo' hacc' hext' hφ' hext'_pk hrt' hroom'
    have hσ : σ' = bumpedBy (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.length σ5 := by
      have h : (Except.ok ((classFeR a.a.p cvGs a.a.rd.recCls a.fe).2,
          Nat.repeat (@IndCtx.bumpGen RState T.I) (classFeR a.a.p cvGs a.a.rd.recCls a.fe).2.length σ5) :
        Except Stop (List (Handle × Option CInfoH) × RState)) = .ok (v, σ') := hm
      cases h
      exact repeat_bumpGen_eq T _ σ5
    rw [hσ] at hrep' hext' hext'_pk
    simp only [IAt, G4.P3.ClassFeR.sig, G4.P3.ClassFeR.out]
    refine out_front (A1 := KCells T.V a.S a.B x') ?_
    rintro vs ⟨hax, hnames, hrtF⟩
    refine wpS_mono_mem ?_ (hE (afterCall _ s') (fw.set 10 (BitVec.ofNat 64 a.fe.ovl.length)) e32 pre σ4 cvGs
      σ5 cw vs x' φ' rt1 rtR rt'
      ⟨set10_length fw hfwl _, by rw [set10_get9 fw hfwl]; exact hfw9, set10_get10 fw hfwl _, he32, rfl,
        hrbx, hrax, hax, hr14, hr15, rfl, hkept, hpb, hplen, hp32, hrto, hlive, hglive, hcvg, hnames,
        hrep', ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo', hacc', hext, Nat.le_trans hφ' hφ,
        ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext' hext_pk hext'_pk, hg64, hpre4, hr64, hcw8,
        hrtF, hroom'⟩)
    simp only [memE, edXR, edXO, Blk.cells, edSaved, set10 fw hfwl, pointsToWords64_cons,
      pointsToWords64_nil, BitVec.add_assoc, BitVec.reduceAdd, sepConj_emp]
    xentU

end ConLecheX86.F2.Prove.F11.DgenREdD
