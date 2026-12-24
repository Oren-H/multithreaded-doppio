import ConLecheX86.F2.Prove.F1.Gap.Obj.Mem
import X86WP.Loop.Tactic
import X86WP.Heap.Pick
import X86WP.Heap.Window
import X86WP.Rules.FlagsMore
import Kraken.X64.Parser

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLeche ConLeche.Frontend

namespace ConLecheX86.Prove.F1.PlacedObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc ConLecheX86.Prove.F1.PiObj
open ConLecheX86.F2.Prove.F1.Gap (Rd Spans Pairs)
open X86WP.Heap.SepProp
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

attribute [local irreducible] ConLecheX86.F2.Prove.F1.Gap.Rd.cells

/-- The memory after a call whose post opens one ghost value under a pure fact. -/
private theorem ol_sat_open1 {α : Type} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp} {m : Mem 64}
    (hm : m ⊨ A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F)) : ∃ a, φ a ∧ m ⊨ A ∗ B ∗ (C a ∗ F) := by
  obtain ⟨h, hh, hk⟩ := hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hh
  obtain ⟨a, hh⟩ := hh
  simp only [] at hh
  rw [sepConj_assoc (⌜φ a⌝), sepConj_pure_left_comm, sepConj_pure_left_comm, pure_sepConj] at hh
  exact ⟨a, hh.1, h, hh.2, hk⟩

variable [XHost]

private theorem ol_wpS_open1 {α : Type} {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {A B F : SepProp} {φ : α → Prop} {C : α → SepProp}
    (h : ∀ a, φ a → X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ (C a ∗ F)))) :
    X86WP.wpS p Q E s (SepProp.Satisfies (A ∗ B ∗ ((∃∗ a, ⌜φ a⌝ ∗ C a) ∗ F))) :=
  fun m hm => let ⟨a, hφ, hm'⟩ := ol_sat_open1 hm; h a hφ m hm'

private theorem ol_rdRO {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop}
    {s : MachineData} {P : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (i off : Nat) (w : Width)
    {addr : BitVec 64} (h : ∃ F, P ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hi : i < W.length) (hoff : off + w.bytes ≤ 8)
    (haddr : addr = a + BitVec.ofNat 64 (8 * i + off))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w ((W.getD i 0#64 >>> (8 * off)).setWidth w.bits) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  let ⟨_, hF⟩ := h; k (PiObj.rdRO_at i off w hF hi hoff haddr)

omit [XHost] in
/-- The kind's area after `Tr`: the top not lower, the base kept. -/
private theorem ol_tr {k o : Nat} {c c' : Cells} (h : Tr k o c c') :
    (areaOf k c).n ≤ (areaOf k c').n ∧ (areaOf k c').b = (areaOf k c).b := by
  obtain ⟨_, _, hI, hR, _⟩ := h
  unfold areaOf
  by_cases h4 : k = 4
  · simp only [h4, ↓reduceIte] at hR ⊢; exact ⟨hR.2.2.1, hR.1⟩
  · simp only [h4, ↓reduceIte] at hI ⊢; exact ⟨hI.2.2.1, hI.1⟩

omit [XHost] in
/-- An OBJLIST row: the object's kind is 3 or 5, so the rank bound is at least 1 and the sub-kind's rank is
below it; the callee's grant at rank `r - 1` is the frame's grant. -/
private theorem ol_rank {r k s : Nat} (hrk : rank k ≤ r)
    (hks : k = 3 ∧ s = 4 ∨ k = 5 ∧ 1 ≤ s ∧ s ≤ 3) :
    1 ≤ r ∧ rank s ≤ r - 1 ∧ dList (r - 1) = dIn r := by
  have h1 : 1 ≤ r ∧ rank s ≤ r - 1 := by
    rcases hks with ⟨rfl, rfl⟩ | ⟨rfl, hs1, hs3⟩
    · have e3 : rank 3 = 1 := rfl
      have e4 : rank 4 = 0 := rfl
      rw [e3] at hrk; rw [e4]; lia
    · have e5 : rank 5 = 2 := rfl
      rw [e5] at hrk
      have hs : rank s ≤ 1 := by unfold rank; split <;> (try split) <;> lia
      lia
  exact ⟨h1.1, h1.2, by simp only [dList, dIn]; lia⟩

omit [XHost] in
private theorem ol_dx {sub : Nat} (h : sub < 256) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 sub))).toNat % 2 ^ 32 = sub := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  lia

set_option maxHeartbeats 1600000 in
theorem r_ol {kk : Nat} (_hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hol : ∀ r' < r, (objlistC r').Meets (dList r') (Kraken.Labels.label! "pi_objlist"))
    (x : OArgs) (Q : Rd) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (kvs : List (String × Json)) (sn : Nat)
    (cc : Cells) (c3 j : Nat) (key : String) (s : MachineData)
    (hE : ERegs x t s (sn ||| 2 ^ j)) (hdi : s.regs.rdi.toBitVec = x.p + BitVec.ofNat 64 c3)
    (hsi : s.regs.rsi.toBitVec = (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * (x.ob + (rowOf x.k j).off)))
    (hax : s.regs.rax.toBitVec = rowAddr x.k j) (hvk : (rowOf x.k j).vk = 4)
    (hfix : Fix r x Q t) (hv : VInv Q x c3 j key kvs sn cc) (hc : c ≤ c3) :
    X86WP.wpS ⸨prog|
  movzbl 22(%rax), %edx
  callq pi_objlist
  jmp pi_obj__after⸩
      (fun s' => X86WP.Runs (Host.addrOf (kk + b0.length + b1.length)) s'
        ((cuts r x Q R ra t).Tgt ((objC r).Outcome (dObj r) (x, Q) R ra t) (8 * (x.L.length + 1 - c) + 6)))
      (fun a s' => X86WP.Runs a s'
        ((cuts r x Q R ra t).Tgt ((objC r).Outcome (dObj r) (x, Q) R ra t) (8 * (x.L.length + 1 - c) + 6)))
      s (SepProp.Satisfies (FMem r x (Q.cells x.S ∗ R) ra t s.regs.rsp.toBitVec (s.regs.rsp.toBitVec ↦₆₄ rowAddr x.k j) cc)) := by
  obtain ⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩ := hE
  have hk1 := hfix.k1
  have hk5 := hfix.k5
  have hj := hv.j_lt
  have hc3 := hv.c_le
  have hL64 : x.L.length < 2 ^ 64 := hfix.li.2
  obtain ⟨hbit, -, -, hoff1, hoffw, hoff256, hsub256, hsub4, -⟩ := rows_ok x.k hk1 hk5 j hj
  have hks := hsub4 hvk
  have hk4 : x.k ≠ 4 := by lia
  have hw2 : width (rowOf x.k j) = 2 := by simp [width, hvk]
  obtain ⟨hr1, hrs, hdl⟩ := ol_rank hfix.rk hks
  have hsb : 1 ≤ (rowOf x.k j).sub ∧ (rowOf x.k j).sub ≤ 4 := by lia
  have hA : ∀ c : Cells, areaOf x.k c = c.IA := fun c => by simp [areaOf, hk4]
  obtain ⟨hnn, hbb⟩ := ol_tr hv.st.tr
  rw [hA, hA] at hnn hbb
  have hob : x.ob + blockWords x.k ≤ x.c.IA.n := by have := hfix.ob; rwa [hA] at this
  have hm16 := tab_m x.k hk1 hk5
  have hrd := descAcc_of ⟨hk1, hk5⟩ hfix.acc.2.2.2.2.2
  rw [descWords_length] at hrd
  have hr22 : X86WP.RdOK (s.regs.rax.toBitVec + 22#64) 1 := by
    rw [hax]; exact hrd.within (by simp only [rowAddr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  have hbit32 : (rowOf x.k j).bit < 2 ^ 32 := by
    rw [hbit]; exact Nat.pow_lt_pow_right (by decide) (by lia)
  have hvs : ((rowsW x.k).getD (4 * j + 2) 0#64 >>> (8 * 6)).setWidth Width.W8.bits =
      BitVec.ofNat 8 (rowOf x.k j).sub := by
    rw [rowsW_get2 hk1 hk5 hj]
    exact row_sub hbit32 (by lia) hoff256 hsub256 (by have := idk_le hk1 hk5 hj; lia)
  unfold FMem
  rw [NatList.ro_split x.p x.L hc3]
  refine ol_rdRO (a := descAddr x.k + 32#64) (W := rowsW x.k) (4 * j + 2) 6 .W8
    (rows_in hk1 hk5 (by xent)) (by rw [rowsW_length]; lia) (by decide)
    (addr := s.regs.rax.toBitVec + 22#64) (by rw [hax]; simp only [rowAddr]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) (fun rs => ?_)
  rw [hvs] at rs
  xrun _hk
  have hol' := hol (r - 1) (by lia)
  xcallHe hol' with ((⟨x.p + BitVec.ofNat 64 c3, x.L.drop c3, (rowOf x.k j).sub, x.S, cc,
      x.ob + (rowOf x.k j).off⟩, Q) : LArgs × Rd) (frame := f1)
  case hd => simp only [dList]; lia
  case hmem =>
    simp only [objlistC]
    rw [hdl]
    xnormt
    xent
  case hal =>
    have h := hfix.al
    rw [hsp] at h
    ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [objlistC]
    refine ⟨⟨hdi, NatList.lineInv_drop hfix.li hv.nolf, ?_, ol_dx hsub256, hsb.1, hsb.2, hrs, ?_, hv.st.ok, ?_⟩, hfix.qok, hfix.spans.drop hc3⟩
    · show s.regs.rsi.toBitVec = _
      rw [hsi, hA, hbb]
    · show s.regs.r14.toBitVec = x.S
      rw [h14]; exact hfix.S
    · lia
  case hacc =>
    simp only [objlistC]
    refine ⟨⟨?_, objAcc_tr hfix.acc hv.st.tr⟩, hfix.qacc⟩
    rw [List.length_drop]
    exact NatList.rd_from hfix.rdL rfl hc3 (by lia)
  case hstk =>
    obtain ⟨hsr, hsw⟩ := hfix.stk
    have hdo : dObj r = 136 + 96 * r := rfl
    rw [hdo] at hsr hsw
    rw [hdl]
    simp only [dIn]
    refine ⟨hsr.within ?_, hsw.within ?_⟩
    all_goals
      simp only [Reg64s.get64]
      rw [hsp]
      ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ob_end hends h14 h15 hkept hm'
      (by simp only [← SepProp.sepConj_assoc]; exact any_frame)))
  case hret =>
    intro s' _
    simp only [objlistC]
    refine ol_wpS_open1 (fun c' hres => ?_)
    obtain ⟨q', vs, ws, os, hrdx, hqL, hnolf, hpv, hvw, hdec, hd0, hd1, htop, hblk, hkeep, hok, h4, hlf⟩ := hres
    simp only [X86WP.afterCall] at hrdx hqL hnolf hpv
    rw [List.length_drop] at hqL
    have hval : Json.parseValue (line (x.L.drop c3)) = some (.arr vs, line (x.L.drop (c3 + q'))) := by
      rw [hpv, drop_line (by rw [List.length_drop]; exact hqL) hnolf]
    xrun _hk
    xcut (.after (c3 + q') (kvs ++ [(key, .arr ws)]) (sn ||| 2 ^ j) c')
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, hkept⟩, ?_, hfix, ?_⟩
      · show s'.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c3 + q')
        rw [hrdx, BitVec.ofNat_add, BitVec.add_assoc]
      · exact ⟨by lia, NatList.nolf_add hv.nolf hnolf, hv.cont _ _ _ hval (vr_list hvk hvw) (by lia),
          ost_objlist hk1 hk5 hfix.ob hv.st hj hv.key hv.free hvk hdec hd0 hd1 htop hblk hkeep hok h4 hlf⟩
    · refine SepProp.Satisfies.mono (fmem_slot r x (Q.cells x.S ∗ R) ra t _ (rowAddr x.k j) _) ?_
      unfold FMem
      rw [NatList.ro_split x.p x.L hc3, ← hdl]
      xnormt
      xsep hm
    · show 8 * (x.L.length + 1 - (c3 + q')) + 1 < 8 * (x.L.length + 1 - c) + 6
      lia

end ConLecheX86.Prove.F1.PlacedObj
