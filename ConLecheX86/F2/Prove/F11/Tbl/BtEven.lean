import ConLecheX86.F2.Prove.F11.Tbl.BtCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallO
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tbl.Code
import ConLecheX86.F2.Prove.F11.Tbl.Contracts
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
import ConLecheX86.F2.Prove.F11.Tbl.SpbCuts
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind
open_if_ns ConLecheX86.Prove.F7
open ConLecheX86.Prove.F11
open_if_ns ConLecheX86.F2.Prove.F7 ConLecheX86.F2.Prove.F11
open_if_ns ConLecheX86.Prove.F11.G2
open_if_ns ConLecheX86.F2.Prove.F11.G2
open ConLecheX86.Prove.F11.Tbl.BlockTablesCode (code)
open ConLecheX86.Prove.F11.Leaf (u32s LiveNm)
open ConLecheX86.Prove.Env.Halves (join32 length_join32)

namespace ConLecheX86.F2.Prove.F11.Tbl.BlockTables
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11.Tbl

open_if_ns ConLecheX86.F2.Prove.F11.Tbl

variable [XHost] (T : TierI)

omit [XHost] in
theorem structCtor_mem {ms : MemberShape} {c : CValH × Nat} (h : ms.structCtor? = some c) : c ∈ ms.ctors := by
  unfold MemberShape.structCtor? at h
  split at h
  · rename_i c' hc
    split at h
    · cases h; rw [hc]; exact List.mem_singleton_self _
    · cases h
  · cases h

omit [XHost] in
theorem ev_p32_region (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  have h := pointsToBytes_memRegion a (unpack32 v)
  rw [← pointsTo32_eq_pointsToBytes] at h
  exact h

omit [XHost] in
theorem ev_words32_region (L : BitVec 64) (vs : List (BitVec 32)) (h : 4 * vs.length ≤ 2 ^ 64) :
    X86WP.Heap.pointsToWords32 L vs ⊢ memRegion L (4 * vs.length) := by
  induction vs generalizing L with
  | nil =>
    simp only [X86WP.Heap.pointsToWords32_nil, List.length_nil, Nat.mul_zero, memRegion_zero]
    exact fun _ h => h
  | cons v vs ih =>
    simp only [X86WP.Heap.pointsToWords32_cons, List.length_cons] at h ⊢
    rw [show 4 * (vs.length + 1) = 4 + 4 * vs.length by lia, memRegion_split _ 4 _ (by lia)]
    exact sepConj_mono (ev_p32_region _ _) (ih (L + 4#64) (by lia))

omit [XHost] in
theorem ev_addr4 (a : BitVec 64) (k : Nat) :
    a + 4#64 + BitVec.ofNat 64 (4 * k) = a + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  change BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * k) = BitVec.ofNat 64 (4 * (k + 1))
  rw [BitVec.ofNat_add_ofNat]; congr 1; lia

omit [XHost] in
theorem ev_addr8 (a : BitVec 64) (k : Nat) :
    a + 8#64 + BitVec.ofNat 64 (8 * k) = a + BitVec.ofNat 64 (8 * (k + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  change BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (8 * (k + 1))
  rw [BitVec.ofNat_add_ofNat]; congr 1; lia

omit [XHost] in
theorem ev_words32_append (a : BitVec 64) (xs ys : List (BitVec 32)) :
    (a ↦₃₂* (xs ++ ys)) = (a ↦₃₂* xs) ∗ ((a + BitVec.ofNat 64 (4 * xs.length)) ↦₃₂* ys) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.nil_append, X86WP.Heap.pointsToWords32_nil, emp_sepConj, List.length_nil, Nat.mul_zero]
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  | cons v xs ih =>
    simp only [List.cons_append, X86WP.Heap.pointsToWords32_cons, List.length_cons, ih (a + 4#64), sepConj_assoc]
    rw [ev_addr4]

omit [XHost] in
theorem ev_words64_append (a : BitVec 64) (xs ys : List (BitVec 64)) :
    (a ↦₆₄* (xs ++ ys)) = (a ↦₆₄* xs) ∗ ((a + BitVec.ofNat 64 (8 * xs.length)) ↦₆₄* ys) := by
  induction xs generalizing a with
  | nil =>
    simp only [List.nil_append, pointsToWords64_nil, emp_sepConj, List.length_nil, Nat.mul_zero]
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]
  | cons v xs ih =>
    simp only [List.cons_append, pointsToWords64_cons, List.length_cons, ih (a + 8#64), sepConj_assoc]
    rw [ev_addr8]

omit [XHost] in
/-- Three word lists one after the other. -/
theorem ev_words3 {q ta rt : BitVec 64} {A B C : List (BitVec 64)} (h1 : q + BitVec.ofNat 64 (8 * A.length) = ta)
    (h2 : ta + BitVec.ofNat 64 (8 * B.length) = rt) :
    (q ↦₆₄* (A ++ B ++ C)) = (q ↦₆₄* A) ∗ (ta ↦₆₄* B) ∗ (rt ↦₆₄* C) := by
  rw [List.append_assoc, ev_words64_append, ev_words64_append, h1, h2]

omit [XHost] in
/-- A table's bytes: the head's three cells, the bodies' slots, the pad (BtTab's `tab_split`). -/
theorem ev_tab_split (ta : BitVec 64) (nF : Nat) (hn : nF < 2 ^ 32) :
    memRegion ta (8 * tabWords nF) = memRegion ta 4 ∗ memRegion (ta + 4#64) 4 ∗ memRegion (ta + 8#64) 8 ∗
      memRegion (ta + 16#64) (4 * nF) ∗ memRegion (ta + 16#64 + BitVec.ofNat 64 (4 * nF)) (4 * (nF % 2)) := by
  have e1 : 8 * tabWords nF = 4 + (4 + (8 + (4 * nF + 4 * (nF % 2)))) := by unfold tabWords; lia
  have a1 : ta + 4#64 + BitVec.ofNat 64 4 = ta + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have a2 : ta + 8#64 + BitVec.ofNat 64 8 = ta + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, memRegion_split ta 4 _ (by lia), memRegion_split (ta + BitVec.ofNat 64 4) 4 _ (by lia)]
  rw [show ta + BitVec.ofNat 64 4 = ta + 4#64 from rfl, a1, memRegion_split (ta + 8#64) 8 _ (by lia), a2,
    memRegion_split (ta + 16#64) (4 * nF) _ (by lia)]

omit [XHost] in
theorem ev_none_bytes {q ta rt rt1 : BitVec 64} {nF : Nat} {ws : List (BitVec 64)} {c f : BitVec 32}
    {p : BitVec 64} {pad : List (BitVec 32)} (hws : 8 * ws.length = ta.toNat - q.toNat) (hq : q.toNat ≤ ta.toNat)
    (hrt : rt.toNat = ta.toNat + 8 * tabWords nF) (hrt1 : rt.toNat ≤ rt1.toNat) (hpad : pad.length = nF % 2)
    (hn : nF < 2 ^ 32) :
    ((q ↦₆₄* ws) ∗ (ta ↦₃₂ c) ∗ ((ta + 4#64) ↦₃₂ f) ∗ ((ta + 8#64) ↦₆₄ p) ∗ memRegion (ta + 16#64) (4 * nF) ∗
      ((ta + 16#64 + BitVec.ofNat 64 (4 * nF)) ↦₃₂* pad) ∗ memRegion rt (rt1.toNat - rt.toNat)) ⊢
      memRegion q (rt1.toNat - q.toNat) := by
  have hta := ta.isLt
  have hrtl := rt.isLt
  have h1 : (q ↦₆₄* ws) ⊢ memRegion q (ta.toNat - q.toNat) := by
    rw [← hws]; exact words_memRegion q ws (by lia)
  have h5 : ((ta + 16#64 + BitVec.ofNat 64 (4 * nF)) ↦₃₂* pad) ⊢
      memRegion (ta + 16#64 + BitVec.ofNat 64 (4 * nF)) (4 * (nF % 2)) := by
    rw [← hpad]; exact ev_words32_region _ pad (by lia)
  have e : memRegion q (rt1.toNat - q.toNat) =
      memRegion q (ta.toNat - q.toNat) ∗ (memRegion ta (8 * tabWords nF) ∗ memRegion rt (rt1.toNat - rt.toNat)) := by
    rw [show 8 * tabWords nF = rt.toNat - ta.toNat by lia, junk_join (by lia) hrt1, junk_join hq (by lia)]
  rw [e, ev_tab_split ta nF hn]
  simp only [sepConj_assoc]
  exact sepConj_mono h1 (sepConj_mono (ev_p32_region _ _) (sepConj_mono (ev_p32_region _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left h5)))))

omit [XHost] in
/-- The frame's five pushed cells given back as bytes (BtLoop's `frame_regions`). -/
theorem ev_frame_regions {r v1 v2 v3 v4 v5 : BitVec 64} {Q : SepProp} {m : Mem 64}
    (hm : m ⊨ ((r + 40#64) ↦₆₄ v1) ∗ ((r + 32#64) ↦₆₄ v2) ∗ ((r + 24#64) ↦₆₄ v3) ∗ ((r + 16#64) ↦₆₄ v4) ∗
      ((r + 8#64) ↦₆₄ v5) ∗ Q) :
    m ⊨ memRegion (r + 40#64) 8 ∗ memRegion (r + 32#64) 8 ∗ memRegion (r + 24#64) 8 ∗ memRegion (r + 16#64) 8 ∗
      memRegion (r + 8#64) 8 ∗ Q :=
  Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
    (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono (pointsTo64_memRegion _ _)
      (sepConj_mono_left (pointsTo64_memRegion _ _)))))) hm

omit [XHost] in
theorem ev_fm_some (es : List (Option ProjTableH)) (t : ProjTableH) :
    (es ++ [some t]).filterMap id = es.filterMap id ++ [t] := by
  simp [List.filterMap_append]

/-- The callee's pure fact inside its records (`spbOut` at `some`), at the `IAt` shape. -/
theorem wpS_pull_out {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {A B C X L M D F : SepProp} {φ : Prop}
    (h : φ → wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (X ∗ (L ∗ M)) ∗ D ∗ F))) :
    wpS p Q E s (Satisfies (A ∗ B ∗ C ∗ (X ∗ ((⌜φ⌝ ∗ L) ∗ M)) ∗ D ∗ F)) := by
  rw [sepConj_assoc (⌜φ⌝)]
  exact wpS_pull4 h

set_option maxHeartbeats 4000000 in
theorem r_even {k : Nat} (hk : XInfixAt code k) (FA : RO → BitVec 64 → BlockShape → Prop) (nd : Nat)
    (hspb : (spbKC T nd).Meets 0 (Kraken.Labels.label! "ib_struct_proj_bodies"))
    (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) (ge : GE T) :
    (cuts2 T FA nd a R ra t).Region ((blockTablesKW T FA (64 + nd)).Outcome 0 a R ra t) (.even ge) := by
  xenter hk
  obtain ⟨⟨htsp, hrbx, hrbp, hr12, hesl, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH,
    hdone, hlvb, hrep, hgeo, hka, hext, hφ, hext_pk, hrt, hroom, henv⟩, hlt, hpa, hsc, heIn, hel, hname, hcwIn, hcwl, hc0, hc0t,
    hc1, hr13, hrax, hrcx, hrdx, hrtta, hta, hta8⟩ := hpre
  obtain ⟨-, -, ⟨⟨-, -, hlive⟩, hFA, hNA⟩, -, hφt, hlim, hneed, -⟩ := id hargs
  obtain ⟨-, hra, hRacc, harea⟩ := id hacc
  rw [hs0] at hneed harea
  have hneed' : a.lo.toNat + (48 + (64 + nd)) ≤ t.regs.rsp.toBitVec.toNat := hneed
  have hs40 : s.regs.rsp.toBitVec.toNat + 40 = t.regs.rsp.toBitVec.toNat := by
    have h1 : t.regs.rsp.toBitVec.toNat = (s.regs.rsp.toBitVec.toNat + 40) % 2 ^ 64 := by
      rw [htsp, BitVec.toNat_add]; rfl
    have := s.regs.rsp.toBitVec.isLt
    lia
  have hts : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec := by rw [htsp]; exact BitVec.add_sub_cancel _ _
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 40) (by lia)
  rw [hts] at hsr hsw
  obtain ⟨hhl, hK, hNP, hRS, hLg, hLps, hMs⟩ := id hH
  have hin' : InRO a.a.R s.regs.rbx.toBitVec ge.hdr := by rw [hrbx]; exact hin
  have hrh : RdOK s.regs.rbx.toBitVec (8 * ge.hdr.length) := ro_acc hRacc hin'
  have hhl8 : 8 < ge.hdr.length := by rw [hhl]; decide
  have heIn' : InRO a.a.R s.regs.r13.toBitVec ge.e := by rw [hr13]; exact heIn
  have hre : RdOK s.regs.r13.toBitVec (8 * ge.e.length) := ro_acc hRacc heIn'
  have hel4 : 4 < ge.e.length := by rw [hel]; decide
  have hcwIn' : InRO a.a.R s.regs.rcx.toBitVec ge.cw := by rw [hrcx]; exact hcwIn
  have hrc : RdOK s.regs.rcx.toBitVec (8 * ge.cw.length) := ro_acc hRacc hcwIn'
  have hcwl2 : 2 < ge.cw.length := by rw [hcwl]; decide
  refine wpS_ex_pure (fun w ⟨hTQ, hwl, hwc, hwf, hwp, hpad⟩ => ?_)
  delta LCells TabCells
  refine wpS_conseq (fun m hm => take_sat hin' (Satisfies.mono (Q := ROCells a.a.R ∗ _) (by xent) hm)) ?_
  refine wpS_conseq (fun m hm => take_sat heIn' (Satisfies.mono (Q := ROCells a.a.R ∗ _) (by xent) hm)) ?_
  refine wpS_conseq (fun m hm => take_sat hcwIn' (Satisfies.mono (Q := ROCells a.a.R ∗ _) (by xent) hm)) ?_
  xrun hk
  have hmsl : (a.a.p.members.getD ge.i default) = a.a.p.members[ge.i] := getD_of_lt hlt
  have hmem_i : a.a.p.members[ge.i] ∈ a.a.p.members := List.getElem_mem hlt
  have hsc' : (a.a.p.members[ge.i]).structCtor? = some (cOf a.a.p ge.i) := by rw [← hmsl]; exact hsc
  have hcmem := structCtor_mem hsc'
  obtain ⟨⟨-, hnmL, -⟩, -, hcL⟩ := hlive.1 _ hmem_i
  have hnF32 : (cOf a.a.p ge.i).2 < 2 ^ 32 := by rw [← hc1]; exact (lo32 ge.cw 1).isLt
  have hnP32 : a.a.p.nP < 2 ^ 32 := by rw [← hNP]; exact (hi32 ge.hdr 1).isLt
  have hrl := hroom.le2
  have hrtl := ge.rt.isLt
  have harea' : StackArea a.lo (t.regs.rsp.toBitVec - 48#64) := harea.below (n := 48) (by lia)
  rw [show t.regs.rsp.toBitVec - 48#64 = s.regs.rsp.toBitVec - 8#64 by rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at harea'
  have hta16 : (ge.ta + 16#64).toNat = ge.ta.toNat + 16 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; unfold tabWords at hrtta; lia
  refine wpS_callKWC T (F := ?F1) (by xtgt) hspb
    (⟨a.S, a.B, a.fe, ge.x, ge.σ, ge.φ, a.lo, a.lim, a.rb, ge.rt, a.rl,
      ⟨(a.a.p.members[ge.i]).declared.name, a.a.p.nP, (cOf a.a.p ge.i).2, (cOf a.a.p ge.i).1.type,
        ge.ta + 16#64⟩⟩ : IArgs T SpbA)
    ?hmem ?h14 ?h15 ?hregs ?hrep ?htop ?hlo ?hneed ?hroom ?hw ?hacc ?hracc ?hxacc ?harea ?hal ?hdf ?hret ?hend
  case hmem =>
    delta IAt
    dsimp only [spbSig]
    xent
  case h14 => rw [h14]; exact hS
  case h15 => rw [h15]; exact hB
  case hregs =>
    refine ⟨?_, ?_, hrdx, ?_, ?_, ?_, ?_, hnP32, hnF32, ?_, ?_⟩
    · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (ge.e.getD 0 0#64 >>> 0)))).toNat = _
      rw [BitVec.ushiftRight_zero, BitVec.setWidth_setWidth_of_le _ (by decide)]
      show (lo32 ge.e 0).toNat = _
      rw [hname, hmsl]; exact hNA _ hmem_i
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 (ge.hdr.getD 1 0#64 >>> 32))).toNat = _
      rw [u32_toNat]; exact hNP
    · show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (ge.cw.getD 0 0#64 >>> 32)))).toNat = _
      rw [BitVec.setWidth_setWidth_of_le _ (by decide)]
      exact hc0t
    · show s.regs.rax.toBitVec + 16#64 = ge.ta + 16#64
      rw [hrax]
    · rw [← hNA _ hmem_i]; exact LiveNm.ext hext hnmL
    · exact LiveE.ext hext (hcL _ hcmem).1.2
    · rw [hta16]; lia
    · show (ge.ta + 16#64).toNat + 4 * (cOf a.a.p ge.i).2 ≤ 2 ^ 64
      rw [hta16]; unfold tabWords at hrtta; lia
  case hrep => exact hrep
  case htop => exact Nat.le_trans hφ hφt
  case hlo => exact hlim
  case hneed => show a.lo.toNat + (64 + nd) + 8 ≤ s.regs.rsp.toBitVec.toNat; lia
  case hroom => exact hroom
  case hw => trivial
  case hacc => exact hka
  case hracc => exact hra.mono hrt hrl
  case hxacc =>
    show WrOK (ge.ta + 16#64) (4 * (cOf a.a.p ge.i).2)
    refine hra.2.2.2.within ?_
    rw [BitVec.toNat_sub, hta16]
    have := a.rt.isLt
    unfold tabWords at hrtta
    lia
  case harea => exact harea'
  case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; lia
  case hdf => first | rfl | exact hdf
  case hend =>
    intro ra' a' s' hg' hm'
    refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibKW.out_end_of T hg' ?_ ?_ hkept ?_))
    · rw [F7.callEntry_r14]; exact h14
    · rw [F7.callEntry_r15]; exact h15
    · (have h0 := hm'; repeat (first | with_reducible exact h0 | replace h0 := any_absorb h0))
  case hret =>
    intro s1 v σ1 x1 φ1 rt1 hM1 hres1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1 henv1
    dsimp only at hM1 hrep1 hgeo1 hka1 hext1 hφ1 hext1_pk hrt1 hroom1
    have hrax1 : s1.regs.rax.toBitVec.toNat = if v.isSome then 1 else 0 := hres1.1
    have hlv1 : ∀ bs, v = some bs → ∀ b ∈ bs.toList, LiveE σ1.store b := hres1.2
    have hrep1' : KRep T.V a.fe x1 σ1 := hrep1
    have hgeo' : IGeom T a.x x1 := ConLecheX86.F2.Prove.F11.IGeom.trans T hgeo hgeo1
    have hext' : a.σ.store.Ext σ1.store := ConLecheX86.Model.Store.Ext.trans hext hext1
    have hext'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
    have hφ' : φ1 ≤ a.φ := Nat.le_trans hφ1 hφ
    have hrt' : a.rt.toNat ≤ rt1.toNat := Nat.le_trans hrt hrt1
    clear hres1 hrep1
    delta IAt
    cases v with
    | none =>
      dsimp only [spbSig, spbOut]
      xstep 2
      focus xrun hk
      rotate_left 1
      case h.hf =>
        rename_i hnz
        exfalso
        have h0 : s1.regs.rax.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hrax1)
        simp [h0] at hnz
      case ht =>
        xend
        have hd' := Done.stop hdone hlt hpa hsc' hM1
        refine ConLecheX86.F2.Prove.F11.ibKW.out_ret T none σ1 x1 φ1 rt1 ?_ (by first | rfl | exact hdf) ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨⟨hd', ?_, hrep1', hgeo', hka1, hext', hφ', hext'_pk, hrt', hroom1⟩, henv1.trans henv⟩ ?_
        · show s.regs.rsp.toBitVec + 48#64 = t.regs.rsp.toBitVec + 8#64
          rw [htsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · exact ⟨fun _ => rfl, fun ts h => by cases h⟩
        · have hu : (s.regs.rsp.toBitVec + 40#64).toNat = t.regs.rsp.toBitVec.toNat := by rw [htsp]
          rw [htsp, frame5s (lo := a.lo) (r := s.regs.rsp.toBitVec) (by lia)]
          rw [hrbp] at hm
          have hm1 := give_sat hcwIn' (Satisfies.mono (Q := (s.regs.rcx.toBitVec ↦₆₄ᵣ* ge.cw) ∗ (ROCells a.a.R ∗ _))
            (by xent) hm)
          have hm2 := give_sat heIn' (Satisfies.mono (Q := (s.regs.r13.toBitVec ↦₆₄ᵣ* ge.e) ∗ (ROCells a.a.R ∗ _))
            (by xent) hm1)
          have hm3 := give_sat hin' (Satisfies.mono (Q := (s.regs.rbx.toBitVec ↦₆₄ᵣ* ge.hdr) ∗ (ROCells a.a.R ∗ _))
            (by xent) hm2)
          have hm4 := ev_frame_regions (Satisfies.mono (Q := ((s.regs.rsp.toBitVec + 40#64) ↦₆₄ ra.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 32#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 24#64) ↦₆₄ t.regs.rbp.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.r12.toBitVec) ∗
            ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.r13.toBitVec) ∗ _) (by xent) hm3)
          have hm5 := Satisfies.mono (sepConj_mono_left (ev_none_bytes (q := a.rt) (rt1 := rt1) hwl hta hrtta hrt1 hpad
            hnF32)) (Satisfies.mono (Q := ((a.rt ↦₆₄* w.ws) ∗ (ge.ta ↦₃₂ w.c) ∗ ((ge.ta + 4#64) ↦₃₂ w.f) ∗
              ((ge.ta + 8#64) ↦₆₄ w.p) ∗ memRegion (ge.ta + 16#64) (4 * (cOf a.a.p ge.i).2) ∗
              ((ge.ta + 16#64 + BitVec.ofNat 64 (4 * (cOf a.a.p ge.i).2)) ↦₃₂* w.pad) ∗
              memRegion ge.rt (rt1.toNat - ge.rt.toNat)) ∗ _) (by xent) hm4)
          simp only [btSig, btOut]
          xsep hm5
    | some bs =>
      dsimp only [spbSig, spbOut]
      refine wpS_pull_out (fun hsz => ?_)
      have hrbpN : s.regs.rbp.toBitVec.toNat = a.rt.toNat := by rw [hrbp]
      have hwq : WrOK s.regs.rbp.toBitVec (a.rl.toNat - a.rt.toNat) := by rw [hrbp]; exact hra.2.2.2
      have hwsl : a.a.p.members.length + 1 ≤ w.ws.length := hTQ.2.1
      have hq : a.rt.toNat + 8 * w.ws.length ≤ a.rl.toNat := by lia
      xrun hk
      case ht =>
        rename_i hz _
        exfalso
        have h1 : s1.regs.rax.toBitVec.toNat = 1 := by simpa using hrax1
        have h2 := congrArg BitVec.toNat hz
        rw [BitVec.toNat_setWidth, h1] at h2
        exact absurd h2 (by decide)
      have hjQ : (s.regs.r12.toBitVec * 8#64 + 8#64).toNat / 8 = 1 + ge.es.length := by
        have := ge.ta.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        lia
      have hta_eq : s.regs.rax.toBitVec = a.rt + BitVec.ofNat 64 (8 * w.ws.length) := by
        rw [hrax]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := ge.ta.isLt; have := a.rt.isLt
        lia
      rw [hjQ, hta_eq]
      have hwf1 : σ1.store.WF := hrep1'.1.wf
      have hb32 : ∀ b ∈ bs.toList, b < 2 ^ 32 := fun b hb => ConLecheX86.F2.Prove.F7.LiveE.lt32 hrep1'.1.wf2 (hlv1 bs rfl b hb)
      have hu32l : (u32s bs.toList).length = (cOf a.a.p ge.i).2 := by simp [u32s, hsz]
      have hvl : (u32s bs.toList ++ w.pad).length % 2 = 0 := by
        rw [List.length_append, hu32l, hpad]; lia
      have htwl : ((w.f ++ w.c) :: w.p :: join32 (u32s bs.toList ++ w.pad)).length =
          tabWords (cOf a.a.p ge.i).2 := by
        rw [List.length_cons, List.length_cons, length_join32 _ hvl, List.length_append, hu32l, hpad]
        unfold tabWords; lia
      have htab : TabAt (tabOf a.a.p a.a.p.members[ge.i] (cOf a.a.p ge.i) bs)
          ((w.f ++ w.c) :: w.p :: join32 (u32s bs.toList ++ w.pad)) :=
        tabAt_of _ w.c w.f w.p w.pad hwc hwf hwp hsz hpad hb32
      have hal1 := hroom1.al_top
      have hal0 := hroom.al_top
      have hw1 : s.regs.rbp.toBitVec + BitVec.ofNat 64
          (8 * (w.ws.set (1 + ge.es.length) (a.rt + BitVec.ofNat 64 (8 * w.ws.length))).length) = ge.ta := by
        rw [List.length_set, hrbp]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := ge.ta.isLt; have := a.rt.isLt
        lia
      have hw2 : ge.ta + BitVec.ofNat 64 (8 * ((w.f ++ w.c) :: w.p :: join32 (u32s bs.toList ++ w.pad)).length) =
          ge.rt := by
        rw [htwl]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := ge.ta.isLt
        lia
      xcut (.loop ⟨ge.i + 1, ge.es ++ [some (tabOf a.a.p a.a.p.members[ge.i] (cOf a.a.p ge.i) bs)], σ1, x1, φ1, rt1,
        ge.hdr⟩)
      · refine ⟨⟨htsp, hrbx, hrbp, ?_, by simp [hesl], h14, h15, ?_, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin,
          hH, ?_, ?_, hrep1', hgeo', hka1, hext', hφ', hext'_pk, hrt', hroom1, henv1.trans henv⟩, hlt⟩
        · show (s.regs.r12.toBitVec + 1#64).toNat = ge.i + 1
          rw [BitVec.toNat_add, hr12]; simp only [BitVec.toNat_ofNat]; have := ge.ta.isLt; lia
        · first | rfl | exact hdf
        · show Done T.I a.a.p a.σ ((ge.es ++ [some _]).filterMap id) (ge.i + 1) σ1
          rw [ev_fm_some]; exact Done.table hdone hlt hpa hsc' hM1
        · show ∀ tb ∈ (ge.es ++ [some (tabOf a.a.p a.a.p.members[ge.i] (cOf a.a.p ge.i) bs)]).filterMap id,
            ∀ b ∈ tb.bodies.toList, LiveE σ1.store b
          rw [ev_fm_some]
          intro tb htb b hb
          rcases List.mem_append.1 htb with h | h
          · exact LiveE.ext hext1 (hlvb tb h b hb)
          · rw [List.mem_singleton.1 h] at hb; exact hlv1 bs rfl b hb
      · have hm1 := give_sat hcwIn' (Satisfies.mono (Q := (s.regs.rcx.toBitVec ↦₆₄ᵣ* ge.cw) ∗ (ROCells a.a.R ∗ _))
          (by xent) hm)
        have hm2 := give_sat heIn' (Satisfies.mono (Q := (s.regs.r13.toBitVec ↦₆₄ᵣ* ge.e) ∗ (ROCells a.a.R ∗ _))
          (by xent) hm1)
        have hm3 := give_sat hin' (Satisfies.mono (Q := (s.regs.rbx.toBitVec ↦₆₄ᵣ* ge.hdr) ∗ (ROCells a.a.R ∗ _))
          (by xent) hm2)
        have hn8 : rt1.toNat - ge.rt.toNat = 8 * ((rt1.toNat - ge.rt.toNat) / 8) := by lia
        rw [hn8] at hm3
        have hm4 := Satisfies.mono (Q := memRegion ge.rt (8 * ((rt1.toNat - ge.rt.toNat) / 8)) ∗ _) (by xent) hm3
        obtain ⟨more, hml, hm5⟩ := sat_front_words (by have := rt1.isLt; lia) hm4
        dsimp only [IbList] at hm5
        refine sat_ex_pure ((w.ws.set (1 + ge.es.length) (a.rt + BitVec.ofNat 64 (8 * w.ws.length))) ++
          ((w.f ++ w.c) :: w.p :: join32 (u32s bs.toList ++ w.pad)) ++ more) ⟨?_, ?_⟩ ?_
        · exact TQPart.push_some hTQ (by lia) _ (by simp only [hesl, hmsl, tabOf]) rfl rfl htwl htab
        · show 8 * List.length _ = rt1.toNat - a.rt.toNat
          rw [List.length_append, List.length_append, List.length_set, htwl, hml]
          unfold tabWords at hrtta ⊢; lia
        · delta LCells
          dsimp only
          rw [ev_words3 hw1 hw2, ← tab_words ge.ta w.c w.f w.p _ hvl, ev_words32_append, hu32l]
          xsep hm5
      · show 2 * (a.a.p.members.length - (ge.i + 1)) + 2 < 2 * (a.a.p.members.length - ge.i) + 1
        lia

end ConLecheX86.F2.Prove.F11.Tbl.BlockTables
