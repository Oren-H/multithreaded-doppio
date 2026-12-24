import ConLecheX86.F2.Prove.F11.G2.IsRecCuts
import ConLecheX86.F2.Prove.F11.G2.Forms
import ConLecheX86.F2.Prove.F11.G4Callees
import ConLecheX86.F2.Prove.F11.KCallees
import ConLecheX86.F2.Prove.F11.LeafForm
import ConLecheX86.F2.Prove.F11.Nest.EForm
import ConLecheX86.F2.Prove.F11.StreamForm
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KArm
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F7.OffCycle
import ConLecheX86.F2.Prove.F11.G0.Code
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G2.IsRec
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G2 ConLecheX86.Prove.F11.G2.IsRec

open_if_ns ConLecheX86.Prove.F11.Leaf
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.G2 ConLecheX86.F2.Prove.F11.Leaf

def r_pi_y : Program := ⸨prog|
ib_is_rec__yes:
  movl $1, %eax
  jmp ib_is_rec__out⸩

def r_pi_no : Program := ⸨prog|
ib_is_rec__no:
  xorl %eax, %eax⸩

def r_pi_out : Program := ⸨prog|
ib_is_rec__out:
  movq %rbp, %rsp
  popq %r13
  popq %r12
  popq %rbp
  popq %rbx
  retq⸩

theorem r_pi_b7 : b7 = r_pi_y ++ r_pi_no ++ r_pi_out := rfl

/-- The function's code with b7 in three blocks. -/
def r_pi_codeS : Program := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ r_pi_y ++ r_pi_no ++ r_pi_out

theorem r_pi_code {k : Nat} [XHost] (hk : XInfixAt code k) : XInfixAt r_pi_codeS k := by
  have e : code = r_pi_codeS := by
    rw [code, r_pi_codeS, r_pi_b7]; simp only [List.append_assoc]
  rw [← e]; exact hk

section Arena

open ConLecheX86.Model.Store

theorem r_pi_entry_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    ∃ ent, st.nodes[h]? = some ent ∧ ent.node = .e v := by
  unfold Store.viewE? Store.node? at hv
  cases hn : st.nodes[h]? with
  | none => simp [hn] at hv
  | some ent =>
    simp only [hn, Option.map_some] at hv
    refine ⟨ent, rfl, ?_⟩
    revert hv
    cases ent.node <;> simp

theorem r_pi_node_of_viewE {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) :
    st.node? h = some (.e v) := by
  obtain ⟨ent, he, hn⟩ := r_pi_entry_of_viewE hv
  unfold Store.node?; rw [he]; simp [hn]

theorem r_pi_words_e_ge (v : NodeE) : 3 ≤ (Node.e v).words := by
  cases v <;> simp only [Node.words] <;> (try split) <;> lia

theorem r_pi_viewE_child {st : Store} (hwf : st.WF2) {h : Handle} {v : NodeE} (hv : st.viewE? h = some v)
    {c : Handle} (hc : c ∈ (Node.e v).kids) (hce : (st.viewE? c).isSome) : c + 3 ≤ h := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hce
  obtain ⟨entc, hec, hnc⟩ := r_pi_entry_of_viewE hw
  obtain ⟨ent, he, hn⟩ := r_pi_entry_of_viewE hv
  have hlt : c < h := hwf.toWF.kids_lt (r_pi_node_of_viewE hv) c hc
  have ha := hwf.toWF.apart c entc h ent hec he hlt
  rw [hnc] at ha
  exact Nat.le_trans (Nat.add_le_add_left (r_pi_words_e_ge w) c) ha

theorem r_pi_viewE_of_decodeE {st : Store} {c : Handle} (hd : (st.decodeE c).isSome) :
    (st.viewE? c).isSome := by
  rw [Store.decodeE.eq_def] at hd
  cases hc : st.viewE? c with
  | none => rw [hc] at hd; simp at hd
  | some _ => rfl

theorem r_pi_opt2_isSome_iff {α β γ : Type} (f : α → β → γ) (a : Option α) (b : Option β) :
    (opt2 f a b).isSome ↔ a.isSome ∧ b.isSome := by
  cases a <;> cases b <;> simp [opt2]

/-- The two expression children of a `forallE` node: expression nodes, 3 units below (M1's 3 words). -/
theorem r_pi_echild {st : Store} (hwf : st.WF2) {h ty b : Handle} (hv : st.viewE? h = some (.forallE ty b)) :
    (st.viewE? ty).isSome ∧ (st.viewE? b).isSome ∧ @LE.le Nat _ (ty + 3) h ∧ @LE.le Nat _ (b + 3) h := by
  have hd := Link.decodeE_isSome_of_view hwf.toWF hv
  rw [Link.decodeE_of_view hwf.toWF hv] at hd
  have hfa : (st.decodeE ty).isSome ∧ (st.decodeE b).isSome := (r_pi_opt2_isSome_iff _ _ _).1 hd
  have hf := r_pi_viewE_of_decodeE hfa.1
  have ha := r_pi_viewE_of_decodeE hfa.2
  have hmf : ty ∈ (Node.e (.forallE ty b)).kids := by simp [Node.kids]
  have hma : b ∈ (Node.e (.forallE ty b)).kids := by simp [Node.kids]
  exact ⟨hf, ha, r_pi_viewE_child hwf hv hmf hf, r_pi_viewE_child hwf hv hma ha⟩

/-- The header unit of an expression node: its tag byte, and its fields. -/
theorem r_pi_viewE_hdr {st : Store} {us : List (BitVec 32)} (har : ArenaOK2 st us) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) :
    (us.getD h 0).toNat % 256 = ConLecheX86.Prove.Store.tagOf (.e v) ∧ FieldsOK2 us h (.e v) :=
  ⟨ConLecheX86.F2.Prove.F11.viewE_tag har hv, ConLecheX86.F2.Prove.F11.viewE_fields har hv⟩

/-- An expression node takes 3 units or more. -/
theorem r_pi_units_e_ge (v : NodeE) : 3 ≤ (Node.e v).units :=
  Nat.le_trans (r_pi_words_e_ge v) (Node.words_le_units _)

/-- A live expression node lies inside the arena (3 units at least), the arena below `2^32` units. -/
theorem r_pi_span {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} {v : NodeE}
    (hv : st.viewE? h = some v) : h + 3 ≤ img.us.length ∧ img.us.length ≤ 2 ^ 32 := by
  obtain ⟨-, hs⟩ := ConLecheX86.F2.Prove.F11.viewE_span hok.wf2 hok.arena hv
  have h3 := r_pi_units_e_ge v
  have := hok.wf2.cap_le
  rw [hok.arena.len] at hs ⊢
  have hs' : @LE.le Nat _ (h + (Node.e v).units) st.cap := hs
  lia

end Arena

/-! ## The arena with the node's two words taken out -/

theorem r_pi_getD_drop (l : List (BitVec 32)) (n i : Nat) : (l.drop n).getD i 0#32 = l.getD (n + i) 0#32 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem r_pi_split (B a0 : BitVec 64) (us : List (BitVec 32)) (n : Nat) (hn : n + 2 < us.length)
    (ha : B + BitVec.ofNat 64 (4 * n) = a0) :
    X86WP.Heap.pointsToWords32 B us = (a0 ↦₃₂ us.getD n 0#32) ∗ (((a0 + 4#64) ↦₃₂ us.getD (n + 1) 0#32) ∗
      (((a0 + 8#64) ↦₃₂ us.getD (n + 2) 0#32) ∗
        (X86WP.Heap.pointsToWords32 B (us.take n) ∗ X86WP.Heap.pointsToWords32 (a0 + 12#64) (us.drop (n + 3))))) := by
  have hd1 : 0 < (us.drop (n + 1)).length := by simp; lia
  have hd2 : 0 < (us.drop (n + 2)).length := by simp; lia
  rw [X86WP.Heap.WordList.words32_cell B us n (by lia), ha,
    X86WP.Heap.WordList.words32_cell _ (us.drop (n + 1)) 0 hd1]
  simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, X86WP.Heap.pointsToWords32_nil, emp_sepConj,
    List.drop_drop]
  rw [X86WP.Heap.WordList.words32_cell _ (us.drop (n + 2)) 0 hd2]
  simp only [Nat.mul_zero, BitVec.add_zero, List.take_zero, X86WP.Heap.pointsToWords32_nil, emp_sepConj,
    List.drop_drop, r_pi_getD_drop]
  rw [show a0 + 4#64 + 4#64 = a0 + 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show a0 + 8#64 + 4#64 = a0 + 12#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia),
    show n + 2 + (0 + 1) = n + 3 by lia, show n + 1 + 0 = n + 1 by lia, show n + 2 + 0 = n + 2 by lia]
  congr 1
  rw [sepConj_left_comm]
  congr 1
  rw [sepConj_left_comm]

/-- The tag byte 7 is the `forallE`'s. -/
theorem r_pi_pi_of_tag {v : NodeE} (h : ConLecheX86.Prove.Store.tagOf (.e v) = 7) :
    ∃ ty b, v = .forallE ty b := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf] at h ⊢

theorem r_pi_tag7 {m : Nat} {w : BitVec m} {t : Nat} (ht : w.toNat % 256 = t) :
    (BitVec.setWidth 8 w = 7#8) ↔ t = 7 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    lia
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    lia

theorem r_pi_frame_body {lo b fb : BitVec 64} {c : Nat} (hfb : fb.toNat + 32 + 4 * c = b.toNat)
    (hlo : lo.toNat ≤ fb.toNat) :
    memRegion lo (b.toNat - lo.toNat) = memRegion fb 8 ∗ (memRegion (fb + 8#64) 8 ∗ (memRegion (fb + 16#64) 8 ∗
      (memRegion (fb + 24#64) 8 ∗ (memRegion (fb + 32#64) (4 * c) ∗ memRegion lo (fb.toNat - lo.toNat))))) := by
  have hb := b.isLt
  have e0 : b.toNat - lo.toNat = (fb.toNat - lo.toNat) + (8 + (8 + (8 + (8 + 4 * c)))) := by lia
  rw [e0, memRegion_split lo _ _ (by lia)]
  have e1 : lo + BitVec.ofNat 64 (fb.toNat - lo.toNat) = fb := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  rw [e1, memRegion_split fb 8 _ (by lia), memRegion_split (fb + BitVec.ofNat 64 8) 8 _ (by lia),
    memRegion_split (fb + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 _ (by lia),
    memRegion_split (fb + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) 8 _ (by lia)]
  have e2 : fb + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = fb + 16#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : fb + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = fb + 24#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : fb + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = fb + 32#64 := by
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e4, e3, e2, sepConj_comm (memRegion lo _)]
  simp only [sepConj_assoc]

/-- **The whole stack area at the return**: the four pushed words above `bp`, the frame words, the names, the
rest of the buffer, the area below `sp`. -/
theorem r_pi_frame {lo sp bp tr : BitVec 64} {k c : Nat} (hk : k ≤ c) (hbp : bp = tr - 32#64)
    (hsb : sp.toNat + 32 + 4 * c = bp.toNat) (hlo : lo.toNat ≤ sp.toNat) (htr : bp.toNat + 32 = tr.toNat) :
    memRegion lo (tr.toNat - lo.toNat) = memRegion bp 8 ∗ (memRegion (bp + 8#64) 8 ∗ (memRegion (bp + 16#64) 8 ∗
      (memRegion (bp + 24#64) 8 ∗ (memRegion sp 8 ∗ (memRegion (sp + 8#64) 8 ∗ (memRegion (sp + 16#64) 8 ∗
        (memRegion (sp + 24#64) 8 ∗ (memRegion (sp + 32#64) (4 * k) ∗
          (memRegion (sp + BitVec.ofNat 64 (32 + 4 * k)) (4 * (c - k)) ∗
            memRegion lo (sp.toNat - lo.toNat)))))))))) := by
  have ht := tr.isLt
  rw [frame4 (lo := lo) (r := tr) (by lia)]
  have e1 : tr - 32#64 = bp := hbp.symm
  have e2 : tr - 24#64 = bp + 8#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : tr - 16#64 = bp + 16#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e4 : tr - 8#64 = bp + 24#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e1, e2, e3, e4, r_pi_frame_body (c := c) hsb hlo,
    show 4 * c = 4 * k + 4 * (c - k) by lia, memRegion_split _ (4 * k) _ (by lia)]
  have e5 : sp + 32#64 + BitVec.ofNat 64 (4 * k) = sp + BitVec.ofNat 64 (32 + 4 * k) := by
    rw [BitVec.add_assoc]; congr 1
    change BitVec.ofNat 64 32 + BitVec.ofNat 64 (4 * k) = _
    rw [BitVec.ofNat_add_ofNat]
  rw [e5]
  simp only [sepConj_assoc]

section Regions

variable [XHost] (T : TierI)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem r_pi_pf {k : Nat} (hk : XInfixAt code k) (nd : Nat) (hnd : nd + 8 ≤ cStackSlack)
    (hma : (mentionsAnyG T nd).Meets 0 (Kraken.Labels.label! "ib_mentions_any"))
    (a : IArgs T ShA) (R : SepProp) (ra : Int64) (t : MachineData) (g : G T) (i j f n : Nat)
    (e : List (BitVec 64)) :
    (cuts T a R ra t).Region ((isRecC T).Outcome 0 a R ra t) (.pi g i j f n e) := by
  xenter hk
  obtain ⟨⟨hbp, hbp2, hsp32, hlimsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
    hgeo, hext, hφ, hext_pk⟩, hik, hr12, hMs, hj, hrbx, hr13, hlive, hnf, hdone⟩ := hpre
  obtain ⟨-, -, -, -, hφt, hlim, -, hroom⟩ := id hargs
  obtain ⟨hka0, -, hRacc, harea⟩ := id hacc
  rw [hs0] at harea
  have hlim' : a.lo.toNat + 331776 ≤ a.lim.toNat := hlim
  have hfr8 := frF_mod (kk T a)
  obtain ⟨hsr, hsw⟩ := harea.guard (slack := 32 + frF (kk T a)) (by lia)
  have hts : t.regs.rsp.toBitVec - BitVec.ofNat 64 (32 + frF (kk T a)) = s.regs.rsp.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have := t.regs.rsp.toBitVec.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  rw [hts] at hsr hsw
  have hbpN : s.regs.rbp.toBitVec.toNat = s.regs.rsp.toBitVec.toNat + frF (kk T a) := by
    have := t.regs.rsp.toBitVec.isLt
    rw [hbp2, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
  have hrbp : RdOK s.regs.rbp.toBitVec 40 := by
    have := hsr.sub (frF (kk T a)) 40 (by lia)
    rwa [← hbp2] at this
  have hrbpw : WrOK s.regs.rbp.toBitVec 40 := by
    have := hsw.sub (frF (kk T a)) 40 (by lia)
    rwa [← hbp2] at this
  have hrsp : RdOK s.regs.rsp.toBitVec 32 := hsr.within (by simp; lia)
  have hwsp : WrOK s.regs.rsp.toBitVec 32 := hsw.within (by simp; lia)
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by lia⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hlive
  have hok := hrep.1
  have hka := ConLecheX86.F2.Prove.F7.KAcc.of_geom hka0 hgeo
  obtain ⟨hn3, hlen⟩ := r_pi_span hok hv
  obtain ⟨htag, hfld⟩ := r_pi_viewE_hdr hok.arena hv
  have hBw : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := by rw [h15, hB]; exact hka.1.2.1
  have ha0 : a.B + BitVec.ofNat 64 (4 * n) = s.regs.r15.toBitVec + s.regs.r13.toBitVec * 4#64 := by
    rw [h15, hB]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hr13]; lia
  delta Fr Top Buf
  simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
  rw [r_pi_split a.B _ g.x.img.us n (by lia) ha0]
  have hk' := r_pi_code hk
  xrun hk'
  ·
    rename_i heq7
    have h7 : ConLecheX86.Prove.Store.tagOf (.e v) = 7 := (r_pi_tag7 htag).1 heq7
    obtain ⟨ty, b, rfl⟩ := r_pi_pi_of_tag h7
    obtain ⟨hw1, hw2⟩ : g.x.img.us.getD (n + 1) 0 = BitVec.ofNat 32 ty ∧
        g.x.img.us.getD (n + 2) 0 = BitVec.ofNat 32 b := hfld
    obtain ⟨hlty, hlb, hty3, hb3⟩ := r_pi_echild hok.wf2 hv
    have hty32 : @LT.lt Nat _ ty (2 ^ 32) := by lia
    have hb32 : @LT.lt Nat _ b (2 ^ 32) := by lia
    have hdx : (BitVec.setWidth 64 (g.x.img.us.getD (n + 1) 0#32)).toNat = ty := by
      rw [show (0#32 : BitVec 32) = 0 from rfl, hw1, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    have hdb : (BitVec.setWidth 64 (g.x.img.us.getD (n + 2) 0#32)).toNat = b := by
      rw [show (0#32 : BitVec 32) = 0 from rfl, hw2, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; lia
    obtain ⟨hhl, hK, -, -, -, -, hMsAll⟩ := id hH
    have hk32 : kk T a < 2 ^ 32 := by
      have := (lo32 g.hdr 0).isLt; unfold ShK BlockShape.k at hK; unfold kk; lia
    have hnl : a.a.p.memberNames.length = kk T a := by simp [BlockShape.memberNames, kk]
    have hn32 : ∀ h ∈ a.a.p.memberNames, h < 2 ^ 32 := by
      intro h hh
      simp only [BlockShape.memberNames, List.mem_map] at hh
      obtain ⟨ms, hms, rfl⟩ := hh
      obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hms
      obtain ⟨e', -, -, hname, -⟩ := hMsAll i' hi'
      rw [← hname]; exact (lo32 e' 0).isLt
    have hfe := frF_eq (kk T a)
    have hkc := k_le_cap (kk T a)
    have hxacc : RdOK (s.regs.rsp.toBitVec + 32#64) (4 * a.a.p.memberNames.length) :=
      hsr.sub 32 _ (by rw [hnl]; lia)
    have harea' : StackArea a.lo (s.regs.rsp.toBitVec - 8#64) := by
      have := harea.below (n := 32 + frF (kk T a) + 8) (by unfold cStackSlack at hnd; lia)
      rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 (32 + frF (kk T a) + 8) = s.regs.rsp.toBitVec - 8#64 by
        apply BitVec.eq_of_toNat_eq
        have := t.regs.rsp.toBitVec.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia] at this
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
    have hφa : g.φ ≤ fuelTop := Nat.le_trans hφ hφt
    xcallK hma with (⟨a.S, a.B, a.fe, g.x, g.σ, g.φ, false, a.lo, a.lim,
        ⟨s.regs.rsp.toBitVec + 32#64, a.a.p.memberNames, ty⟩⟩ : KArgs T.V MaA) (frame := F1)
    case hmem =>
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      rw [r_pi_split a.B _ g.x.img.us n (by lia) ha0]
      xent
    case h14 => rw [h14]; exact hS
    case h15 => rw [h15]; exact hB
    case hregs =>
      refine ⟨rfl, ?_, hdx, hlty, (show a.a.p.memberNames.length < 2 ^ 32 by lia), hn32⟩
      show (BitVec.ofNat 64 (kk T a)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia), hnl]
    case hrep => exact hrep
    case hn => exact hφa
    case htop => exact hφa
    case hlo => exact hlim
    case hneed => show a.lo.toNat + nd + 8 ≤ s.regs.rsp.toBitVec.toNat; unfold cStackSlack at hnd; lia
    case hacc => exact hka
    case hxacc => exact hxacc
    case harea => exact harea'
    case hal => exact hal0
    case hdf => first | rfl | exact hdf
    case hend =>
      intro ra' a' s' hg' hm'
      refine Runs.done (Or.inl (ConLecheX86.F2.Prove.F11.ibC.out_end_of T hg' ?_ ?_ hkept ?_))
      · rw [F7.callEntry_r14]; exact h14
      · rw [F7.callEntry_r15]; exact h15
      · iterate 8 apply any_absorb
        exact hm'
    case hret =>
      intro s1 v1 σ1 x1 φ1 hM1 hres1 hrep1 hgeo1 hext1 hφ1 hext1_pk
      have hM1' : @mentionsAnyConst RState T.I a.a.p.memberNames ty g.σ = .ok (v1, σ1) := hM1
      have hgeo' : KGeom T.V a.x x1 := ConLecheX86.F2.Prove.F7.KGeom.trans hgeo hgeo1
      have hext' : a.σ.store.Ext σ1.store := ConLecheX86.Model.Store.Ext.trans hext hext1
      have hext'_pk := (ConLecheX86.F2.Prove.F7.KPadsKept.trans hext hext1 hext_pk hext1_pk)
      have hφ' : φ1 ≤ a.φ := Nat.le_trans hφ1 hφ
      delta ConLecheX86.F2.Prove.F7.KAt
      dsimp only
      xrun hk'
      ·
        rename_i hz
        have hv1 : v1 = false := resB_false hres1 hz
        subst hv1
        xcut (.pi ⟨g.hdr, σ1, x1, φ1⟩ i j f b e)
        · refine ⟨⟨hbp, hbp2, hsp32, hlimsp, h14, h15, rfl, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH,
            hrep1, hgeo', hext', hφ', hext'_pk⟩, hik, hr12, hMs, hj, hrbx, hdb, LiveE.ext hext1 hlb, by lia, ?_⟩
          rw [hdone]
          exact restP_false T a.a.p i j f n ty b g.σ σ1 hv hM1'
        · delta Fr Top Buf
          dsimp only
          xnormt
          xsep hm
        · show (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + b <
            (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + n
          lia
      ·
        rename_i hnz
        have hv1 : v1 = true := resB_true hres1 hnz
        subst hv1
        xend
        have hres : @blockIsRec RState T.I a.a.p a.σ = .ok (true, σ1) := by
          rw [hdone]; exact restP_true T a.a.p i j f n ty b g.σ σ1 hv hM1'
        refine ConLecheX86.F2.Prove.F11.ibC.out_ret T true σ1 x1 φ1 a.rt ?_ rfl ⟨rfl, rfl, rfl, rfl, h14, h15⟩ hkept
          ⟨hres, rfl, hrep1, ConLecheX86.F2.Prove.F11.IGeom.of_kgeom T hgeo', ConLecheX86.F2.Prove.F7.KAcc.of_geom hka0 hgeo', hext', hφ', hext'_pk, Nat.le_refl _,
            hroom⟩ ?_
        · show s.regs.rbp.toBitVec + 40#64 = t.regs.rsp.toBitVec + 8#64
          rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        · have hul : (u32s a.a.p.memberNames).length = kk T a := by rw [List.length_map, hnl]
          have hm2 := Satisfies.mono (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left
            (words32_memRegion (s.regs.rsp.toBitVec + 32#64) (u32s a.a.p.memberNames) (by rw [hul]; lia)))))
            hm
          rw [hul] at hm2
          have htr : s.regs.rbp.toBitVec.toNat + 32 = t.regs.rsp.toBitVec.toNat := by lia
          have hsb : s.regs.rsp.toBitVec.toNat + 32 + 4 * capN (kk T a) = s.regs.rbp.toBitVec.toNat := by lia
          have hlo0 : a.lo.toNat ≤ s.regs.rsp.toBitVec.toNat := by unfold cStackSlack at hnd; lia
          have htr' : t.regs.rsp.toBitVec = s.regs.rbp.toBitVec + 32#64 := by rw [hbp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
          rw [r_pi_frame (k := kk T a) (c := capN (kk T a)) (by lia) hbp hsb hlo0 htr, htr']
          simp only [isRecSig, pure_sepConj_of_true]
          xsep hm2
  ·
    rename_i hne7
    have htag' : ConLecheX86.Prove.Store.tagOf (.e v) ≠ 7 := by
      intro h7
      exact beq_eq_false_iff_ne.1 hne7 ((r_pi_tag7 htag).2 h7)
    have hnpi : ∀ ty b, v ≠ .forallE ty b := by
      rintro ty b rfl; exact htag' rfl
    have hmod := restP_other T a.a.p i j f n v g.σ hv hnpi
    xcut (.ctor g i (j + 1) e)
    · refine ⟨⟨hbp, hbp2, hsp32, hlimsp, h14, h15, hdf, hkept, hS, hB, ⟨s0, hs0, hargs, hacc⟩, hal, hin, hH, hrep,
        hgeo, hext, hφ, hext_pk⟩, hik, hr12, hMs, by lia, ?_, ?_⟩
      · show s.regs.rbx.toBitVec + 24#64 = CsAddr g.hdr e (j + 1)
        rw [hrbx]; unfold CsAddr; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      · rw [hdone, hmod]
    · have hc : BitVec.ofNat 64 (nC T a i - j) - 1#64 = BitVec.ofNat 64 (nC T a i - (j + 1)) := by
        have : nC T a i - j < 2 ^ 64 := by
          have := (hi32 e 2).isLt; have := hMs.2.2.1; lia
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        lia
      rw [hc, ← r_pi_split a.B _ g.x.img.us n (by lia) ha0] at hm
      delta Fr Top Buf
      dsimp only
      simp only [ConLecheX86.F2.Prove.F7.KCells, StoreCells2]
      xnormt
      xsep hm
    · show (kk T a - i - 1) * 2 ^ 70 + (nC T a i - (j + 1)) * 2 ^ 34 + (2 ^ 34 - 1) <
        (kk T a - i - 1) * 2 ^ 70 + (nC T a i - j) * 2 ^ 34 + n
      lia

end Regions

end ConLecheX86.F2.Prove.F11.G2.IsRec
