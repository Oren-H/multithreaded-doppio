import ConLecheX86.Prove.F1.PiObjDisp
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

namespace ConLecheX86.Prove.F1.PiObj

open ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.Obj ConLecheX86.Prove.F1.Desc
open ConLeche.Json (parseValue parseMembers parseAfterMember parseStringRest skipWs)

variable [XHost]

/-- A load from a read-only word list, stated at the goal (the memory assertion taken from it). -/
theorem wpS_rdRO {prog : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} {a : BitVec 64} {W : List (BitVec 64)} (i off : Nat) (w : Width) {addr : BitVec 64}
    (h : ∃ F, P ⊢ (a ↦₆₄ᵣ* W) ∗ F) (hi : i < W.length) (hoff : off + w.bytes ≤ 8)
    (haddr : addr = a + BitVec.ofNat 64 (8 * i + off))
    (k : X86WP.MemRd (SepProp.Satisfies P) addr w ((W.getD i 0#64 >>> (8 * off)).setWidth w.bits) →
      X86WP.wpS prog Q E s (SepProp.Satisfies P)) :
    X86WP.wpS prog Q E s (SepProp.Satisfies P) :=
  let ⟨_, hF⟩ := h; k (rdRO_at i off w hF hi hoff haddr)

omit [XHost] in
theorem sw_pow {j : Nat} (hj : j < 32) : BitVec.setWidth 64 (BitVec.ofNat 32 (2 ^ j)) = BitVec.ofNat 64 (2 ^ j) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hj
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]

omit [XHost] in
/-- `leaq (%rbp,%rsi,8),%rsi` on the row's zero-extended offset byte: the row's words of the block. -/
private theorem mb_rsi {b : BitVec 64} {ob off : Nat} (h : off < 256) :
    b + BitVec.ofNat 64 (8 * ob) + BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 off)) * 8#64 =
      b + BitVec.ofNat 64 (8 * (ob + off)) := by
  bv_omega

set_option maxHeartbeats 4000000 in
theorem r_member {kk : Nat} (hk : XInfixAt code kk) (r : Nat) (hr : r ≤ 2)
    (hws : SkipWs.skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws"))
    (hkey : Key.keyC.Meets 0 (Kraken.Labels.label! "pi_key"))
    (hol : ∀ r' < r, (objlistC r').Meets (dList r') (Kraken.Labels.label! "pi_objlist"))
    (x : OArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c : Nat) (kvs : List (String × Json)) (sn : Nat)
    (cc : Cells) :
    (cuts r x R ra t).Region ((objC r).Outcome (dObj r) x R ra t) (.member c kvs sn cc) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hbx, hfix, hinv⟩ := hpre
  obtain ⟨hcL, hnolfc, hcont, hst⟩ := hinv
  have hk1 := hfix.k1
  have hk5 := hfix.k5
  have hLI := hfix.li
  have hL64 : x.L.length < 2 ^ 64 := hLI.2
  obtain ⟨FD, hFD⟩ := descImg_key hk1 hk5
  have hdacc := hfix.acc.2.2.2.2.2
  have hrd := descAcc_of ⟨hk1, hk5⟩ hdacc
  rw [descWords_length] at hrd
  have hrc : X86WP.RdOK s.regs.rbx.toBitVec (x.L.length - c) := NatList.rd_from hfix.rdL hbx hcL (by omega)
  have hdo : dObj r = dIn r + 48 := by simp only [dObj, dIn]; omega
  have hdi : dIn r = 32 + 96 * r := rfl
  have hsw : X86WP.WrOK (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 (dIn r)) (dIn r + 56) := by
    have h2 := hfix.stk.2
    rw [hsp, hdo] at h2
    exact h2.within (by rw [hdi]; bv_omega)
  have hr12 : X86WP.RdOK s.regs.r12.toBitVec 4 := by rw [h12]; exact hrd.within (by simp; omega)
  rw [FMem, NatList.ro_split x.p x.L hcL, ← hbx]
  xrun hk
  refine wpS_rdRO (a := descAddr x.k) (W := descWords x.k) 0 0 .W32 (addr := s.regs.r12.toBitVec)
    (desc_in hk1 hk5 (by xent)) (by rw [descWords_length]; omega) (by decide) (by rw [h12]; simp)
    (fun rm => ?_)
  rw [descWords_get0] at rm
  xrun hk
  have hm16 := tab_m x.k hk1 hk5
  have hrL := rowsW_length x.k
  xcallHe hkey with (⟨s.regs.rbx.toBitVec, x.L.drop c, descAddr x.k + 32#64, rowsW x.k, (tabOf x.k).m⟩ :
    Key.Args) (frame := f1)
  case hd => omega
  case hmem =>
    simp only [Key.keyC, memRegion_zero]
    rw [hFD]
    xnormt
    xent
  case hal =>
    show s.regs.rsp.toBitVec.toNat % 16 = 0
    have := hfix.al
    rw [hsp] at this
    bv_omega
  case hdf => exact hdf
  case hargs =>
    refine ⟨rfl, NatList.lineInv_drop hLI hnolfc, by show s.regs.r12.toBitVec + 32#64 = _; rw [h12], ?_,
      by show (tabOf x.k).m < 2 ^ 31; omega, by show 4 * (tabOf x.k).m ≤ (rowsW x.k).length; omega⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (tabOf x.k).m >>> 0))).toNat % 2 ^ 32 = _
    simp only [BitVec.ushiftRight_zero, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  case hacc =>
    refine ⟨by rw [List.length_drop]; exact hrc, ?_⟩
    rw [hrL]
    exact hrd.within (by bv_omega)
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
    exact ⟨X86WP.RdOK.within_wr hsw (by rw [hdi]; bv_omega), hsw.within (by rw [hdi]; bv_omega)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (ob_end (st := s') hends h14 h15 hkept hm'
      (by simp only [← SepProp.sepConj_assoc]; exact any_frame)))
  case hret =>
    intro s1 hres
    obtain ⟨n, cs, j, hrdx, hrax, hj, hnL, hnolf, htxt, hlet, hlen, hpack⟩ := hres
    simp only [X86WP.afterCall] at hrdx hrax hj hnL hnolf htxt hlet hlen hpack
    simp only [List.length_drop] at hnL
    have hj' : j < (tabOf x.k).m := hj
    obtain ⟨hbit, hv1, hv4, hoff1, hoffw, hoff256, hsub256, hsub4, hk4⟩ := rows_ok x.k hk1 hk5 j hj'
    have hj16 : j < 16 := by omega
    have hbit32 : (rowOf x.k j).bit < 2 ^ 32 := by
      rw [hbit]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hvb : ((rowsW x.k).getD (4 * j + 2) 0#64 >>> (8 * 0)).setWidth Width.W32.bits =
        BitVec.ofNat 32 (2 ^ j) := by
      rw [rowsW_get2 _ hj', Nat.mul_zero, BitVec.ushiftRight_zero, ← hbit]
      exact row_bit hbit32 (by omega) hoff256 hsub256
    have hrw16 : X86WP.RdOK (s.regs.r12.toBitVec + s1.regs.rax.toBitVec <<< 5 + 48#64) 4 := by
      rw [h12, hrax]; exact hrd.within (by bv_omega)
    have hrw53 : X86WP.RdOK (s.regs.r12.toBitVec + s1.regs.rax.toBitVec <<< 5 + 53#64) 1 := by
      rw [h12, hrax]; exact hrd.within (by bv_omega)
    have hrw52 : X86WP.RdOK (s.regs.r12.toBitVec + s1.regs.rax.toBitVec <<< 5 + 52#64) 1 := by
      rw [h12, hrax]; exact hrd.within (by bv_omega)
    have hrw54 : X86WP.RdOK (s.regs.r12.toBitVec + s1.regs.rax.toBitVec <<< 5 + 54#64) 1 := by
      rw [h12, hrax]; exact hrd.within (by bv_omega)
    have ha53 : s.regs.r12.toBitVec + s1.regs.rax.toBitVec <<< 5 + 53#64 =
        descAddr x.k + 32#64 + BitVec.ofNat 64 (8 * (4 * j + 2) + 5) := by rw [h12, hrax]; bv_omega
    have ha52 : s.regs.r12.toBitVec + s1.regs.rax.toBitVec <<< 5 + 52#64 =
        descAddr x.k + 32#64 + BitVec.ofNat 64 (8 * (4 * j + 2) + 4) := by rw [h12, hrax]; bv_omega
    have ha54 : s.regs.r12.toBitVec + s1.regs.rax.toBitVec <<< 5 + 54#64 =
        descAddr x.k + 32#64 + BitVec.ofNat 64 (8 * (4 * j + 2) + 6) := by rw [h12, hrax]; bv_omega
    have hslot : s.regs.r12.toBitVec + s1.regs.rax.toBitVec <<< 5 + 32#64 = rowAddr x.k j := by
      rw [h12, hrax, rowAddr]; bv_omega
    have hjL : 4 * j + 2 < (rowsW x.k).length := by omega
    have hvo : ((rowsW x.k).getD (4 * j + 2) 0#64 >>> (8 * 5)).setWidth Width.W8.bits =
        BitVec.ofNat 8 (rowOf x.k j).off := by
      rw [rowsW_get2 _ hj']
      exact row_off hbit32 (by omega) hoff256 hsub256
    have hvv : ((rowsW x.k).getD (4 * j + 2) 0#64 >>> (8 * 4)).setWidth Width.W8.bits =
        BitVec.ofNat 8 (rowOf x.k j).vk := by
      rw [rowsW_get2 _ hj']
      exact row_vk hbit32 (by omega) hoff256 hsub256
    have hvs : ((rowsW x.k).getD (4 * j + 2) 0#64 >>> (8 * 6)).setWidth Width.W8.bits =
        BitVec.ofNat 8 (rowOf x.k j).sub := by
      rw [rowsW_get2 _ hj']
      exact row_sub hbit32 (by omega) hoff256 hsub256
    simp only [Key.keyC]
    xrun hk
    refine wpS_rdRO (a := descAddr x.k + 32#64) (W := rowsW x.k) (4 * j + 2) 0 .W32
      (addr := s.regs.r12.toBitVec + s1.regs.rax.toBitVec <<< 5 + 48#64)
      ⟨_, by xent⟩ (by omega) (by decide) (by rw [h12, hrax]; bv_omega) (fun rb => ?_)
    rw [hvb] at rb
    have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by
      have := hfix.al
      rw [hsp] at this
      bv_omega
    xrun hk
    · xend
      exact ob_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
    rename_i hz _
    have hsn32 := ost_lt hst
    have hfree : sn.testBit j = false := by
      rw [h13, sw_pow (by omega)] at hz
      exact (test_bit hsn32 (by omega)).mp hz
    have hcn : c + n ≤ x.L.length := by omega
    have hnolfcn : 0x0A#8 ∉ x.L.take (c + n) := NatList.nolf_add hnolfc hnolf
    have hrdx' : s1.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c + n) := by
      rw [hrdx, hbx, NatList.ofNat_add2]
    rw [NatList.ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := n) (by rw [List.length_drop]; omega),
      NatList.drop_drop', ← hrdx]
    xcallHe hws with (⟨s1.regs.rdx.toBitVec, x.L.drop (c + n)⟩ : LineArgs) (frame := f2)
    case hd => omega
    case hmem =>
      simp only [SkipWs.skipWsC, memRegion_zero]
      xnormt
      xent
    case hal => exact hal0
    case hdf => rfl
    case hargs => exact ⟨rfl, NatList.lineInv_drop hLI hnolfcn⟩
    case hacc =>
      show X86WP.RdOK _ (x.L.drop (c + n)).length
      rw [List.length_drop]
      exact NatList.rd_from hfix.rdL hrdx' hcn (by omega)
    case hstk =>
      show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨X86WP.RdOK.within_wr hsw (by rw [hdi]; bv_omega), hsw.within (by rw [hdi]; bv_omega)⟩
    case hend => intro _ _ _ h; exact h.elim
    case hret =>
      intro s2 hres2
      obtain ⟨k2, hk2, hrdx2, hrax2, hnolf2, hws2⟩ := hres2
      simp only [X86WP.afterCall] at hrdx2 hrax2 hk2 hnolf2 hws2
      simp only [List.length_drop] at hk2
      have hc2L : c + n + k2 < x.L.length := by omega
      have hrdx2' : s2.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c + n + k2) := by
        rw [hrdx2, hrdx', NatList.ofNat_add2]
      have hrd2 : X86WP.RdOK s2.regs.rdx.toBitVec (x.L.length - (c + n + k2)) :=
        NatList.rd_from hfix.rdL hrdx2' (by omega) (by omega)
      simp only [SkipWs.skipWsC]
      xnormt
      refine NatList.wpS_rd (a := s1.regs.rdx.toBitVec) (L := x.L.drop (c + n)) k2
        (addr := s2.regs.rdx.toBitVec) (by xent)
        (by simp only [List.length_drop]; omega) hrdx2 (fun r2 => ?_)
      have hb2' : x.L[c + n + k2] = (x.L.drop (c + n)).getD k2 0#8 := (NatList.getD_dropk hc2L).symm
      generalize hb2 : (x.L.drop (c + n)).getD k2 0#8 = b2 at r2 hb2'
      have hnolf3 : 0x0A#8 ∉ x.L.take (c + n + k2) := NatList.nolf_add hnolfcn hnolf2
      have hws1 : skipWs (line (x.L.drop (c + n))) = line (x.L.drop (c + n + k2)) := by
        rw [← hws2, NatList.line_drop_eq (by simp only [List.length_drop]; omega) hnolf2, NatList.drop_drop']
      xrun hk
      · xend
        exact ob_rej hm (by simp only [← SepProp.sepConj_assoc]; exact any_frame) h14 h15 rfl hkept
      rename_i h58
      have hnolf4 : 0x0A#8 ∉ x.L.take (c + n + k2 + 1) :=
        NatList.nolf_succ hnolf3 hc2L (by rw [hb2', h58]; decide)
      have hcol : line (x.L.drop (c + n + k2)) = 0x3A :: line (x.L.drop (c + n + k2 + 1)) := by
        rw [NatList.line_cons_of hc2L hb2' (by rw [h58]; decide), h58]; rfl
      rw [NatList.ro_split s1.regs.rdx.toBitVec (x.L.drop (c + n)) (c := k2 + 1)
        (by simp only [List.length_drop]; omega), NatList.drop_drop', show c + n + (k2 + 1) = c + n + k2 + 1 by omega]
      xcallHe hws with (⟨s1.regs.rdx.toBitVec + BitVec.ofNat 64 (k2 + 1), x.L.drop (c + n + k2 + 1)⟩ : LineArgs)
        (frame := f3)
      case hd => omega
      case hmem =>
        simp only [SkipWs.skipWsC, memRegion_zero]
        xnormt
        xent
      case hal => exact hal0
      case hdf => rfl
      case hargs =>
        refine ⟨?_, NatList.lineInv_drop hLI hnolf4⟩
        show s2.regs.rdx.toBitVec + 1#64 = _
        rw [hrdx2, NatList.ofNat_add2]
      case hacc =>
        show X86WP.RdOK _ (x.L.drop (c + n + k2 + 1)).length
        rw [List.length_drop]
        exact NatList.rd_from hfix.rdL (by rw [hrdx', NatList.ofNat_add2, show c + n + (k2 + 1) = c + n + k2 + 1 by omega])
          (by omega) (by omega)
      case hstk =>
        show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64)
        exact ⟨X86WP.RdOK.within_wr hsw (by rw [hdi]; bv_omega), hsw.within (by rw [hdi]; bv_omega)⟩
      case hend => intro _ _ _ h; exact h.elim
      case hret =>
        intro s3 hres3
        obtain ⟨k3, hk3, hrdx3, hrax3, hnolf5, hws3⟩ := hres3
        simp only [X86WP.afterCall] at hrdx3 hrax3 hk3 hnolf5 hws3
        simp only [List.length_drop] at hk3
        have hws4 : skipWs (line (x.L.drop (c + n + k2 + 1))) = line (x.L.drop (c + n + k2 + 1 + k3)) := by
          rw [← hws3, NatList.line_drop_eq (by simp only [List.length_drop]; omega) hnolf5, NatList.drop_drop']
        have hnolf6 : 0x0A#8 ∉ x.L.take (c + n + k2 + 1 + k3) := NatList.nolf_add hnolf4 hnolf5
        have hrdx3' : s3.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 (c + n + k2 + 1 + k3) := by
          rw [hrdx3, hrdx', NatList.ofNat_add2, NatList.ofNat_add2, show c + n + (k2 + 1 + k3) = c + n + k2 + 1 + k3 by omega]
        xrun hk
        refine wpS_rdRO (a := descAddr x.k + 32#64) (W := rowsW x.k) (4 * j + 2) 5 .W8
          (addr := s.regs.r12.toBitVec + s1.regs.rax.toBitVec <<< 5 + 53#64)
          ⟨_, by xent⟩ hjL (by decide) ha53 (fun ro => ?_)
        rw [hvo] at ro
        xrun hk
        refine wpS_rdRO (a := descAddr x.k + 32#64) (W := rowsW x.k) (4 * j + 2) 4 .W8
          (addr := s.regs.r12.toBitVec + s1.regs.rax.toBitVec <<< 5 + 52#64)
          ⟨_, by xent⟩ hjL (by decide) ha52 (fun rv => ?_)
        rw [hvv] at rv
        have hkeyj : Key.ofString (String.ofList cs) = keyOf x.k j := key_of_pack hk1 hk5 hj' hlet hlen hpack
        obtain ⟨l₁, hq, hs⟩ := key_str (L := x.L) (c := c) (n := n) (by rw [List.length_drop]; omega) hnolf htxt
        have hV : VInv x (c + n + k2 + 1 + k3) j (String.ofList cs) kvs sn cc :=
          ⟨by omega, hnolf6, contA_member hcont hq hs hws1 hcol hws4, hj', hkeyj, hfree, hst⟩
        have hr13 : s.regs.r13.toBitVec ||| BitVec.setWidth 64 (BitVec.ofNat 32 (2 ^ j)) =
            BitVec.ofNat 64 (sn ||| 2 ^ j) := by
          rw [h13, sw_pow (by omega)]; exact or_bit hsn32 (by omega)
        have hrsi : s.regs.rbp.toBitVec +
            BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 8 (rowOf x.k j).off)) * 8#64 =
            (areaOf x.k x.c).b + BitVec.ofNat 64 (8 * (x.ob + (rowOf x.k j).off)) := by
          rw [hbp]; exact mb_rsi hoff256
        refine X86WP.wpS_conseq (fun m hm => ?_) (r_disp hk r hr hol x R ra t c kvs sn cc (c + n + k2 + 1 + k3) j
          (String.ofList cs) _ ⟨hsp, hbp, h12, hr13, h14, h15, rfl, hkept⟩ hrdx3' hrsi hslot hfix hV (by omega))
        show (FMem r x R ra t s.regs.rsp.toBitVec (s.regs.rsp.toBitVec ↦₆₄ rowAddr x.k j) cc).Satisfies m
        simp only [SkipWs.skipWsC] at hm
        rw [hslot] at hm
        unfold FMem
        rw [hFD, NatList.ro_split x.p x.L hcL, ← hbx,
          NatList.ro_split s.regs.rbx.toBitVec (x.L.drop c) (c := n) (by rw [List.length_drop]; omega),
          NatList.drop_drop', ← hrdx,
          NatList.ro_split s1.regs.rdx.toBitVec (x.L.drop (c + n)) (c := k2 + 1)
            (by simp only [List.length_drop]; omega),
          NatList.drop_drop', show c + n + (k2 + 1) = c + n + k2 + 1 by omega]
        xnormt
        xsep hm

end ConLecheX86.Prove.F1.PiObj
