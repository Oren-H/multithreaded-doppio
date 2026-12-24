import ConLecheX86.Plain.F2.Prove.F1.PsLines2WipeB

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off)
open ConLecheX86.Prove.F1.Lines (enc)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1 ConLecheX86.Prove.F1.PsLines

variable {V : Tables2} {W : RestView} [XHost] {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop}

/-- Table 0: one block of 64 bytes, then the next, or the next table. -/
theorem r_wipe0 {k : Nat} (hk : XInfixAt code k) (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp)
    (ra : Int64) (t : MachineData) (j : Nat) (p : PState) (q : PImg V (withTab W)) (g : Rd) (rest : List (BitVec 64)) :
    (cuts LG room dc x R ra t).Region ((ConLecheX86.F2.Prove.Twin.psLinesCT V (withTab W) room).Outcome (dc + 80) x R ra t)
      (.wipe .num j p q g rest) := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hkept, hlm, hok, hacc, hgr, hkp, hidk, hstk, hdc, l1, l2, l3, hax, hj, hlen, hkeys, hcx, hdx⟩ := hpre
  have hj : j < 512 := hj
  have hlen : rest.length = 8 * (512 - j) := hlen
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, r', rfl⟩ := eight (r := rest) (by omega)
  simp only [List.length_cons] at hlen
  have hcx : s.regs.rcx.toBitVec = s.regs.r14.toBitVec + BitVec.ofNat 64 (2097152 + 64 * j) := hcx
  have hdx : s.regs.rdx.toBitVec = s.regs.r14.toBitVec + BitVec.ofNat 64 2129920 := hdx
  have hwT : RdTabAcc s.regs.r14.toBitVec := by rw [h14]; exact hacc.2.2.2.2
  have w1 : WrOK s.regs.rcx.toBitVec 64 := by rw [hcx]; exact rdTab_wr hwT _ 64 (by omega) (by omega)
  clear hwT
  have hstk0 := hstk
  obtain ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hb : s.regs.rcx.toBitVec = s.regs.r14.toBitVec + 2097152#64 + BitVec.ofNat 64 (64 * j) := by
    rw [hcx, BitVec.ofNat_add, BitVec.add_assoc]
  have hcmp : s.regs.rcx.toBitVec + 64#64 = s.regs.rdx.toBitVec ↔ j + 1 = 512 := by
    rw [hcx, hdx]
    constructor
    · intro h
      have h' : BitVec.ofNat 64 (2097152 + 64 * j) + 64#64 = BitVec.ofNat 64 2129920 := by
        rw [BitVec.add_assoc] at h
        exact BitVec.add_right_inj _ |>.1 h
      have h2 := congrArg BitVec.toNat h'
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h2
      omega
    · intro h
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  obtain ⟨hk0, hk1, hk2⟩ := hkeys
  rw [loopMem_rd, rdCells_keys, hk0, ← h14, words_block _ _ j hb]
  generalize hF1 : ((s.regs.r14.toBitVec + 2097152#64) ↦₆₄* List.replicate (8 * j) 0#64) = F1
  generalize hF2 : ((s.regs.rcx.toBitVec + 64#64) ↦₆₄* r') = F2
  generalize hF3 : RdN s.regs.r14.toBitVec g = F3
  unfold LoopF
  generalize hF4 : memRegion (s.regs.rsp.toBitVec - 8#64 - BitVec.ofNat 64 dc) dc = F4
  have hP : ∀ (s' : MachineData) (m' : DataMem) (Z : List (BitVec 64)), Z = List.replicate 4096 0#64 → s'.regs.rsp = s.regs.rsp → s'.regs.r14 = s.regs.r14 →
      s'.regs.r15 = s.regs.r15 → s'.df = false → Kept t s' → s'.regs.rax = s.regs.rax →
      s'.regs.rcx.toBitVec = s.regs.r14.toBitVec + 2162688#64 → s'.regs.rdx.toBitVec = s.regs.r14.toBitVec + 2170880#64 →
      WipeRegs room dc x t .nam 0 p q { g with kn := Z } g.km { s' with dmem := m' } := by
    intro s' m' Z hZ e1 e2 e3 e4 e5 e6 e7 e8
    refine ⟨by show _ = s'.regs.rsp.toBitVec + _; rw [e1]; exact hsp, e2.trans h14, e3.trans h15, e4, e5, hlm, hok, hacc, hgr, hkp, hidk, hstk0, hdc,
      l1, l2, l3, by show s'.regs.rax.toBitVec = _; rw [e6]; exact hax, by decide, hk1, ⟨hZ, rfl, hk2⟩, ?_, ?_⟩
    · show s'.regs.rcx.toBitVec = s'.regs.r14.toBitVec + BitVec.ofNat 64 (2162688 + 64 * 0)
      rw [e7, e2, Nat.mul_zero, Nat.add_zero]
    · show s'.regs.rdx.toBitVec = s'.regs.r14.toBitVec + BitVec.ofNat 64 (2162688 + 64 * 128)
      rw [e8, e2]
  have hs : s.regs.rax = ⟨0#64⟩ := by
    rcases h : s.regs.rax with ⟨v⟩
    rw [h] at hax
    exact congrArg _ hax
  xrun hk stops ["ps_plain__wipe", "ps_plain__wipe_namt", "ps_plain__wipe_lstt"]
  ·
    rename_i hne
    have hj' : j + 1 < 512 := by
      have : ¬ (s.regs.rcx.toBitVec + 64#64 = s.regs.rdx.toBitVec) := by simpa using hne
      rw [hcmp] at this; omega
    xcut (.wipe .num (j + 1) p q { g with kn := List.replicate (8 * (j + 1)) 0#64 ++ r' } r')
    · exact ⟨hsp, h14, h15, hdf, hkept, hlm, hok, hacc, hgr, hkp, hidk, hstk0, hdc, l1, l2, l3, hax, hj', by show _ = 8 * (512 - (j + 1)); omega,
        ⟨rfl, hk1, hk2⟩, by
          show s.regs.rcx.toBitVec + 64#64 = s.regs.r14.toBitVec + BitVec.ofNat 64 (2097152 + 64 * (j + 1))
          rw [hcx, BitVec.add_assoc, show 2097152 + 64 * (j + 1) = 2097152 + 64 * j + 64 by omega, BitVec.ofNat_add (2097152 + 64 * j)], hdx⟩
    · rw [hax] at hm
      rw [loopMem_rd, rdCells_keys, ← h14]
      show m ⊨ (((s.regs.r14.toBitVec + 2097152#64) ↦₆₄* (List.replicate (8 * (j + 1)) 0#64 ++ r')) ∗ ((s.regs.r14.toBitVec + 2162688#64) ↦₆₄* g.km) ∗ ((s.regs.r14.toBitVec + 2359296#64) ↦₆₄* g.kl) ∗ RdN s.regs.r14.toBitVec g) ∗ LoopF dc x R ra t q g s.regs.rsp.toBitVec
      rw [← rep_block, words_block _ _ j hb, hF1, hF2, hF3]
      unfold LoopF
      rw [hF4]
      xsep hm
    · show 150 * 2 + (512 - (j + 1)) < 150 * 2 + (512 - j)
      omega
  ·
    rename_i heq
    rw [hs]
    have hj' : j + 1 = 512 := hcmp.1 (by simpa using heq)
    have hr' : r' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr'
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = List.replicate 4096 0#64 := ⟨_, rfl⟩
    have hm0 : List.replicate (8 * j) 0#64 ++ 0#64 :: 0#64 :: 0#64 :: 0#64 :: 0#64 :: 0#64 :: 0#64 :: 0#64 :: [] = Z :=
      (zeros_last j 512 4096 hj' (by decide)).trans hZ.symm
    refine exit_cut (Cut.wipe Tb.nam 0 p q { g with kn := Z } g.km) rfl (fun m hm => ⟨?_, ?_, ?_⟩)
    · exact hP _ _ _ hZ rfl rfl rfl hdf ⟨hkept.1, hkept.2.1, hkept.2.2.1, hkept.2.2.2⟩ hs.symm rfl rfl
    · rw [← hs, hax] at hm
      show m ⊨ LoopMem dc x R ra t q { g with kn := Z } s.regs.rsp.toBitVec
      rw [loopMem_rd, rdCells_keys, ← h14]
      show m ⊨ (((s.regs.r14.toBitVec + 2097152#64) ↦₆₄* Z) ∗ ((s.regs.r14.toBitVec + 2162688#64) ↦₆₄* g.km) ∗ ((s.regs.r14.toBitVec + 2359296#64) ↦₆₄* g.kl) ∗ RdN s.regs.r14.toBitVec g) ∗ LoopF dc x R ra t q g s.regs.rsp.toBitVec
      rw [← hm0, words_block _ _ j hb, hF1, hF2, hF3]
      unfold LoopF
      rw [hF4]
      xsep hm
    · show 150 * 1 + (128 - 0) < 150 * 2 + (512 - j)
      omega

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
