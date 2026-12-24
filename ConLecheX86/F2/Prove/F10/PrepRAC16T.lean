import ConLecheX86.F2.Prove.F10.PrepRAC16
import ConLecheX86.F2.Prove.F10.PartPrepTwinC16
import ConLecheX86.F2.Prove.F10.PrepCutsC16T
import ConLecheX86.F2.Prove.F10.HoistSpecC16
import ConLecheX86.F2.Prove.F10.PrepC
import ConLecheX86.F2.Prove.F10.PrepCC16
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Prep ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Decl
open ConLecheX86.F2.Prove.F10.Prep ConLecheX86.F2.Prove.F10.PrepPure
open ConLecheX86.Prove.F10.Prep (OrderImg OrderCells OrderAcc ofOrder)

namespace ConLecheX86.F2.Prove.F10.PrepareC16
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F10 ConLecheX86.Prove.F10.PrepareC16

variable [XHost]

/-- The placement of the block `pr_prepare__a_ind` in the function's code. -/
theorem code_ind {k : Nat} (hk : XInfixAt code k) : XInfixAt b3 (k + b0.length + b1.length + b2.length) := by
  unfold code at hk
  iterate 15 replace hk := X86WP.infix_append_left hk
  exact X86WP.Loop.infix_right_at hk (by simp only [List.length_append, Nat.add_assoc])

set_option maxHeartbeats 2000000 in
theorem r_aRecT {H : HoistSpec} (K : H.Img → H.Img → Prop) {k : Nat} (hk : XInfixAt code k) (dh : Nat) (x : Args H) (R : SepProp)
    (ra : Int64) (t : MachineData) (cs : List (BitVec 32)) :
    (cuts dh x R ra t).Region ((F2.Prove.F10.PrepTwinC16.prPrepCK H K).Outcome (dh + 48) x R ra t) (.aRec cs) := by
  xenter hk
  obtain ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
    ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h9, h10, h11, h12, h13⟩, hr6, hrn, ⟨hcl, hcd⟩, hpk⟩ := hpre
  have hS := hsa.1
  have hBw : RdOK s.regs.r15.toBitVec (4 * x.img.us.length) := hsa.2.1
  have hDw : WrOK x.d.db (8 * x.d.dw.length) := hda.2.1
  have hKw : WrOK x.d.bb (8 * x.d.bw.length) := hda.2.2
  have hOw : WrOK x.o.ob (4 * cs.length) := by rw [hcl]; exact hoa
  have hnc := hds.nle
  have hc58 := hds.cap58
  have htb := hds.tle
  have hb32 := hds.bcap32
  have hdl := hds.dlen
  have hbl := hds.blen
  have hcs6 : x.d.n ≤ cs.length := by rw [hcl]; exact Nat.le_trans hds.nle hcap.1
  simp only [fr, body, StoreCells2, DeclCells, OrderCells]
  rw [← h11] at hOw ⊢
  rw [← h12] at hKw ⊢
  rw [← h9] at hDw ⊢
  have hshl : s.regs.rbx.toBitVec <<< 5 = BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    congr 1; lia
  xstep 6
  rotate_left
  · rename_i hne _ _
    have hrN : s.regs.rbx.toBitVec.toNat < x.d.n := by
      have h1 : s.regs.rbx.toBitVec ≠ s.regs.r10.toBitVec := by simpa using hne
      rw [h10] at h1
      have h2 : s.regs.rbx.toBitVec.toNat ≠ x.d.n := by
        intro h; apply h1; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
      lia
    obtain ⟨d0, hd0, hrec⟩ := rec_of x hds hpre5 hr6 hrN
    have htag := hrec.tag
    rw [hshl]
    xstep 4
    rotate_left
    ·
      rename_i hT
      have i0 : (BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat)).toNat / 8 = 4 * s.regs.rbx.toBitVec.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia
      have i1 : (s.regs.r9.toBitVec + BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat) + 8#64 -
          s.regs.r9.toBitVec).toNat / 8 = 4 * s.regs.rbx.toBitVec.toNat + 1 := by
        have e : s.regs.r9.toBitVec + BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat) + 8#64 - s.regs.r9.toBitVec =
            BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat + 8) := by
          rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat) = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia
      have i1' : (BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat) + 8#64).toNat / 8 =
          4 * s.regs.rbx.toBitVec.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32 * s.regs.rbx.toBitVec.toNat) (by lia)]
        simp only [BitVec.toNat_ofNat]; lia
      rw [i0] at hT
      simp only [i0, i1, i1']
      have hT' : declTag d0 ≠ 6 := by rw [← htag]; exact tag_ne _ hT
      have hnames := flat_names hrec hT'
      have hrdx : BitVec.setWidth 64 (BitVec.setWidth 32 (x.d.dw.getD (4 * s.regs.rbx.toBitVec.toNat + 1) 0#64)) =
          BitVec.ofNat 64 ((x.d.dw.getD (4 * s.regs.rbx.toBitVec.toNat + 1) 0#64).toNat % 2 ^ 32) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        try lia
      rw [hrdx]
      have hmem0 : d0 ∈ x.ds.toList := List.mem_of_getElem? hd0
      obtain ⟨hn3, hfl⟩ := hkf d0 hmem0 _ (by rw [hnames]; exact List.mem_singleton_self _)
      have hnm32 : (x.d.dw.getD (4 * s.regs.rbx.toBitVec.toNat + 1) 0#64).toNat % 4294967296 < 4294967296 :=
        Nat.mod_lt _ (by decide)
      have hnames' : namesH d0 = [(x.d.dw.getD (4 * s.regs.rbx.toBitVec.toNat + 1) 0#64).toNat % 4294967296] :=
        hnames
      have hfl' : ∀ k < 5, (nflag x.img.us ((x.d.dw.getD (4 * s.regs.rbx.toBitVec.toNat + 1) 0#64).toNat % 4294967296)
          = k + 1 ↔ x.keys[k]? = some ((x.d.dw.getD (4 * s.regs.rbx.toBitVec.toNat + 1) 0#64).toNat % 4294967296)) :=
        hfl
      have i2 := addr4 s.regs.r15.toBitVec ((x.d.dw.getD (4 * s.regs.rbx.toBitVec.toNat + 1) 0#64).toNat % 4294967296) 20
        hnm32 (by decide)
      have hn3' : (x.d.dw.getD (4 * s.regs.rbx.toBitVec.toNat + 1) 0#64).toNat % 4294967296 + 6 ≤ x.img.us.length := hn3
      clear hnames hfl hn3 hrdx
      generalize (x.d.dw.getD (4 * s.regs.rbx.toBitVec.toNat + 1) 0#64).toNat % 4294967296 = nm at hnm32 hnames' hfl' i2 hn3' ⊢
      have hkl := ra_keys_len x hpre5 hkeys
      have hrb : (s.regs.rbx.toBitVec + 1#64).toNat = s.regs.rbx.toBitVec.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; lia
      have hnext := ra_flat_next x.keys x.ds.toList cs s.regs.rbx.toBitVec.toNat (nflag x.img.us nm) nm d0
        (by lia) hr6 (by lia) hd0 hnames' hkl hfl' hpk
      have hF32 : nflag x.img.us nm < 32 := by unfold nflag; exact Nat.mod_lt _ (by decide)
      have j1 : (4 * nm + 20) / 4 = nm + 5 := by lia
      have j2 : (4 * nm + 20) % 4 = 0 := by lia
      have hnmN : (BitVec.ofNat 64 nm).toNat = nm := by rw [BitVec.toNat_ofNat]; lia
      xstep 5
      rotate_left
      · rename_i hja
        simp only [i2, j1, j2, hnmN, Nat.reduceMul, ra_flag] at hja ⊢
        obtain ⟨hF1, hF6⟩ := ra_ja _ hF32 hja
        rw [ra_rcx _ hF1 hF6]
        have hi4 : (BitVec.ofNat 64 (nflag x.img.us nm - 1) * 4#64).toNat / 4 = nflag x.img.us nm - 1 := by
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
        have hsw1 : BitVec.setWidth 32 (s.regs.rbx.toBitVec + 1#64) =
            BitVec.ofNat 32 (s.regs.rbx.toBitVec.toNat + 1) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; lia
        xrun hk
        · rename_i hz
          rw [hi4] at hz
          have hz' : cs.getD (nflag x.img.us nm - 1) 0#32 ≠ 0#32 := by simpa using hz
          rw [ra_stepT_full cs _ _ hz'] at hnext
          xcut (.aRec cs)
          · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
              ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h9, h10, h11, h12, h13⟩, ?_, ?_, ⟨hcl, hcd⟩, ?_⟩
            · rw [hrb]; lia
            · rw [hrb]; lia
            · rw [hrb]; exact hnext
          · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
            rw [← h9, ← h11, ← h12]
            xnormt
            xsep hm
          · rw [hrb]; lia
        · rename_i hz
          rw [hi4] at hz
          have hset := ra_stepT_set cs _ s.regs.rbx.toBitVec.toNat hF1 hF6 hz
          have hl' := stepT_length cs (nflag x.img.us nm) s.regs.rbx.toBitVec.toNat
          have hd' := stepT_drop5 cs (nflag x.img.us nm) s.regs.rbx.toBitVec.toNat
          rw [hset] at hnext hl' hd'
          simp only [hi4, hsw1]
          xcut (.aRec (cs.set (nflag x.img.us nm - 1) (BitVec.ofNat 32 (s.regs.rbx.toBitVec.toNat + 1))))
          · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
              ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h9, h10, h11, h12, h13⟩, ?_, ?_,
              ⟨by rw [hl', hcl], by rw [hd', hcd]⟩, ?_⟩
            · rw [hrb]; lia
            · rw [hrb]; lia
            · rw [hrb]; exact hnext
          · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
            rw [← h9, ← h11, ← h12]
            xnormt
            xsep hm
          · rw [hrb]; lia
      · rename_i hja
        xrun hk
        simp only [i2, j1, j2, hnmN, Nat.reduceMul, ra_flag] at hja
        have hskip := ra_stepT_skip cs (nflag x.img.us nm) s.regs.rbx.toBitVec.toNat (ra_ja_t _ hF32 hja)
        rw [hskip] at hnext
        xcut (.aRec cs)
        · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
            ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h9, h10, h11, h12, h13⟩, ?_, ?_, ⟨hcl, hcd⟩, ?_⟩
          · rw [hrb]; lia
          · rw [hrb]; lia
          · rw [hrb]; exact hnext
        · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
          rw [← h9, ← h11, ← h12]
          xnormt
          xsep hm
        · rw [hrb]; lia
    ·
      have hbI := code_ind hk
      refine X86WP.Loop.exit_goto_at hbI (X86WP.Loop.label_head hbI rfl) rfl ?_
      xstep 8
      · xend; exact prep_endT (Or.inr (Or.inr rfl)) h14 h15 hdf hkept (by give_mem hm)
      rename_i hT hjae
      have i0 : (BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat)).toNat / 8 = 4 * s.regs.rbx.toBitVec.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia
      have i3 : (s.regs.r9.toBitVec + BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat) + 24#64 -
          s.regs.r9.toBitVec).toNat / 8 = 4 * s.regs.rbx.toBitVec.toNat + 3 := by
        have e : s.regs.r9.toBitVec + BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat) + 24#64 - s.regs.r9.toBitVec =
            BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat + 24) := by
          rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat) = D; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
        rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia
      have i3' : (BitVec.ofNat 64 (32 * s.regs.rbx.toBitVec.toNat) + 24#64).toNat / 8 =
          4 * s.regs.rbx.toBitVec.toNat + 3 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32 * s.regs.rbx.toBitVec.toNat) (by lia)]
        simp only [BitVec.toNat_ofNat]; lia
      rw [i0] at hT
      have hT6 : declTag d0 = 6 := by rw [← htag]; exact tag_eq _ hT
      obtain ⟨blk, nP, rfl, hblk⟩ := ind_block hrec hT6
      simp only [i3, i3'] at hjae ⊢
      generalize x.d.dw.getD (4 * s.regs.rbx.toBitVec.toNat + 3) 0#64 = w3 at hjae hblk ⊢
      rw [h13] at hjae
      have ho : w3.toNat < x.d.top := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at hjae; lia
      have ho8 : (w3 * 8#64).toNat = 8 * w3.toNat := by
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; lia
      obtain ⟨nT, nC, nR, hT16, hC16, hR16, hlen, hhd, hkind, hwords, hmems⟩ := hblk
      have hblk' : BlockAt x.d.bw x.d.top w3.toNat blk :=
        ⟨nT, nC, nR, hT16, hC16, hR16, hlen, hhd, hkind, hwords, hmems⟩
      have ho8' : (w3 * 8#64).toNat / 8 = w3.toNat := by rw [ho8]; lia
      xrun hk
      · simp only [ho8']
        have hdi := ra_hdr _ nT nC nR hhd hT16 hC16 hR16
        have hr8 : (s.regs.r13.toBitVec - w3 - 1#64).toNat = x.d.top - (w3.toNat + 1) := by
          rw [h13]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
        xcut (.aMem cs blk [])
        · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
            ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, ⟨h9, h10, h11, h12, h13⟩, hr6, hrN, ⟨hcl, hcd⟩,
            fun k hk => by rw [pickIn_nil]; exact hpk k hk, ⟨nP, hd0⟩, by simp, Nat.zero_le _, ?_, by lia,
            ⟨w3.toNat + 1, ?_, by lia, ?_, ?_⟩⟩
          · rw [hdi]; simp only [List.length_nil]; lia
          · rw [ra_rsi _ _ (by lia), h12]
          · rw [hr8]
          · simpa using hmems
        · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
          rw [← h9, ← h11, ← h12]
          xnormt
          xsep hm
        · rw [hdi]; lia
  · rename_i heq
    xrun hk
    have hrN : s.regs.rbx.toBitVec.toNat = x.d.n := by
      rw [heq, h10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have hsz : x.d.n = 5 + x.ds.toList.length := by
      rw [hds.size, Array.size_append, hpre5, Array.length_toList]
    have hkl := ra_keys_len x hpre5 hkeys
    xcut (.cK cs)
    · refine ⟨⟨hsp, hal, h14, h15, hdf, hkept, hsr, hsw, ⟨hok, hds, hpre5, hkeys, hkf, hcap, hneeds⟩,
        ⟨hsa, hda, hoa, hha⟩, hn6, hn28, ht30, hdh⟩, h10, h11, ⟨hcl, hcd⟩, ?_, by simp, ?_⟩
      · intro k hk
        have e : s.regs.rbx.toBitVec.toNat - 5 = x.ds.toList.length := by lia
        rw [hpk k hk, e, pickAt_all _ _ _ (by lia)]
      · intro k1 j h1; simp at h1
    · simp only [fr, body, StoreCells2, DeclCells, OrderCells]
      rw [← h9, ← h11, ← h12]
      xnormt
      xsep hm
    · lia

end ConLecheX86.F2.Prove.F10.PrepareC16
