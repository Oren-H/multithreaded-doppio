import ConLecheX86.Prove.F9.LpsNodup

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)
open ConLecheX86.Prove.F1.Decl (u32At lpsWords)

namespace ConLecheX86.Prove.F9.LpsNodup

/-! ## The contract: `lpsNodupC` with the word list held READ-ONLY -/

/-- `lpsNodupC` with `pointsToWords64RO` in pre and post: the word list is READ, not lent read-write.
`args`, `acc` and `res` are the native contract's own fields. -/
def lpsNodupRC [XHost] : Contract Args where
  pre x _ := x.lb ↦₆₄ᵣ* x.lw
  args x t := lpsNodupC.args x t
  post x _ _ := x.lb ↦₆₄ᵣ* x.lw
  res x t s := lpsNodupC.res x t s
  acc x t := lpsNodupC.acc x t

/-! ## The load of handle `r`, read-only -/

/-- `ld_cell` over the read-only atom (`MemRd.of_words64RO_word` for `MemRd.of_words64_word`). -/
theorem ld_cellR {P F : SepProp} {lb rdi r : BitVec 64} {lw : List (BitVec 64)} {o : Nat} {as : List Nat}
    (h : P ⊢ (lb ↦₆₄ᵣ* lw) ∗ F) (hdi : rdi = lb + BitVec.ofNat 64 (8 * o) + 4#64)
    (hcells : ∀ i (hi : i < as.length), u32At lw o (i + 1) = as[i])
    (hlen : o + lpsWords as.length ≤ lw.length) (hr : r.toNat < as.length) :
    X86WP.MemRd (SepProp.Satisfies P) (rdi + r * 4#64) .W32 (BitVec.ofNat 32 (as.getD r.toNat 0)) := by
  rw [hdi, ld_addr, ← ld_val hcells hr]
  have hw : lpsWords as.length = (as.length + 2) / 2 := rfl
  exact MemRd.of_words64RO_word h (by have : (r.toNat + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
                                      show 4 * ((r.toNat + 1) % 2) + 4 ≤ 8; omega)
    (by rw [hw] at hlen; omega)

/-! ## The cut table, read-only -/

variable [XHost]

/-- `cuts` with the read-only atom in `mem`; the cut predicates are the native's (`LoopRegs`, `Outer`,
`Inner`) and the measure is unchanged. -/
def cutsR (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "lps_nodup" | .outer => "lps_nodup__i" | .inner => "lps_nodup__j"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        Untouched t s ∧ lpsNodupRC.args x s ∧ lpsNodupRC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .outer => fun s => LoopRegs x t s ∧ s.regs.rcx.toBitVec.toNat ≤ x.as.length ∧
        Outer x.as s.regs.rcx.toBitVec.toNat
    | .inner => fun s => LoopRegs x t s ∧ s.regs.rcx.toBitVec.toNat < s.regs.rdx.toBitVec.toNat ∧
        s.regs.rdx.toBitVec.toNat ≤ x.as.length ∧
        s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (x.as.getD s.regs.rcx.toBitVec.toNat 0) ∧
        Outer x.as s.regs.rcx.toBitVec.toNat ∧
        Inner x.as s.regs.rcx.toBitVec.toNat s.regs.rdx.toBitVec.toNat
  mem
    | _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((x.lb ↦₆₄ᵣ* x.lw) ∗ R))
  meas
    | .entry => fun _ => (x.as.length + 1) * (x.as.length + 2)
    | .outer => fun s => (x.as.length - s.regs.rcx.toBitVec.toNat) * (x.as.length + 2) + x.as.length + 1
    | .inner => fun s => (x.as.length - s.regs.rcx.toBitVec.toNat) * (x.as.length + 2) +
        (x.as.length - s.regs.rdx.toBitVec.toNat)

/-- A return of `lps_nodup`, read-only pre (`ln_ret`). -/
theorem lnR_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hun : Untouched t st)
    (hres : st.regs.rax.toBitVec = if ConLecheX86.Model.nodupH x.as then 1#64 else 0#64)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((x.lb ↦₆₄ᵣ* x.lw) ∗ R)) :
    lpsNodupRC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres, hun⟩
  apply sysv_ret_mem (by omega)
  simp only [lpsNodupRC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono ?_ hm
  exact SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)

/-! ## The three regions -/

theorem r_outerR {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsR x R ra t).Region (lpsNodupRC.Outcome 0 x R ra t) .outer := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, hi, ho⟩ := hpre
  have hn : x.as.length < 2 ^ 60 := by have := len_lt hlen; omega
  xrun hk
  ·
    rename_i hne
    have hlt := idx_lt hsi (by omega) hi hne
    have hrd := ld_cellR (mem_front (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (x.lb ↦₆₄ᵣ* x.lw) R) hdi hcells hlen hlt
    have hra : X86WP.RdOK (s.regs.rdi.toBitVec + s.regs.rcx.toBitVec * 4#64) 4 := ld_acc hacc hdi hlen hlt
    have hs1 := succ_toNat hlt (by omega)
    xrun hk
    xcut .inner
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, ?_, ?_, ?_, ho, ?_⟩
      · rw [hs1]; omega
      · rw [hs1]; omega
      · rfl
      · rw [hs1]; exact inner_start _ _
    · exact hm
    · rw [hs1]; exact m_out_in _ _ hlt
  ·
    rename_i heq
    have hn' := idx_eq hsi (by omega) heq
    xend
    rw [hsp] at hm
    refine lnR_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
    show (1#64 : BitVec 64) = _
    rw [hn'] at ho
    simp only [nodupH_of_outer ho, ↓reduceIte]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_innerR {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsR x R ra t).Region (lpsNodupRC.Outcome 0 x R ra t) .inner := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, hij, hj, hax, ho, hin⟩ := hpre
  have hn : x.as.length < 2 ^ 60 := by have := len_lt hlen; omega
  xrun hk
  ·
    rename_i hne
    have hlt := idx_lt hsi (by omega) hj hne
    have hrd := ld_cellR (mem_front (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) (x.lb ↦₆₄ᵣ* x.lw) R) hdi hcells hlen hlt
    have hra : X86WP.RdOK (s.regs.rdi.toBitVec + s.regs.rdx.toBitVec * 4#64) 4 := ld_acc hacc hdi hlen hlt
    have hs1 := succ_toNat hlt (by omega)
    have hlti : s.regs.rcx.toBitVec.toNat < x.as.length := by omega
    have hvi := as_lt hcells hlti
    have hvj := as_lt hcells hlt
    xrun hk
    ·
      rename_i hne2
      have hne3 : x.as.getD s.regs.rdx.toBitVec.toNat 0 ≠ x.as.getD s.regs.rcx.toBitVec.toNat 0 := by
        intro he
        rw [hax, he] at hne2
        simp at hne2
      xcut .inner
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, ?_, ?_, hax, ho, ?_⟩
        · rw [hs1]; omega
        · rw [hs1]; omega
        · rw [hs1]; exact inner_succ hin hne3
      · exact hm
      · rw [hs1]; exact m_in _ _ _ hlt
    ·
      rename_i heq2 _
      rw [hax, ofNat32_eq_iff hvi hvj] at heq2
      xend
      rw [hsp] at hm
      refine lnR_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept hun ?_ hm
      show (0#64 : BitVec 64) = _
      simp only [not_nodupH hij hlt heq2.symm, Bool.false_eq_true, ↓reduceIte]
  ·
    rename_i heq
    have hn' := idx_eq hsi (by omega) heq
    have hlti : s.regs.rcx.toBitVec.toNat < x.as.length := by omega
    have hs1 := succ_toNat hlti (by omega)
    xrun hk
    xcut .outer
    · refine ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, ?_, ?_⟩
      · rw [hs1]; omega
      · rw [hs1]; rw [hn'] at hin; exact outer_succ ho hin
    · exact hm
    · rw [hs1, hn']; exact m_in_out _ _ hlti

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
theorem r_entryR {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cutsR x R ra t).Region (lpsNodupRC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hun, ⟨hdi, hsi, hcells, hlen, h58⟩, hacc, hrS⟩ := hpre
  xrun hk
  xcut .outer
  · exact ⟨⟨hsp, hsaved, hdf, hkept, hun, hdi, hsi, hcells, hlen, h58, hacc, hrS⟩, Nat.zero_le _, outer_zero _⟩
  · exact hm
  · exact m_entry _

/-! ## The result -/

/-- **`lps_nodup` meets its READ-ONLY contract** on every host that holds its code, at every placement `k`. -/
theorem lpsNodupRO_meets_code {k : Nat} (hk : XInfixAt code k) :
    lpsNodupRC.Meets 0 (Kraken.Labels.label! "lps_nodup") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cutsR x R ra t).runs_label
    (fun | .entry => r_entryR hk x R ra t | .outer => r_outerR hk x R ra t | .inner => r_innerR hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

/-- **`lps_nodup` meets `lpsNodupRC`**: the code the reader reads from the pinned text, placed anywhere in any host program, for every input, every caller's
frame and return address, with the word list held READ-ONLY throughout. -/
theorem lps_nodupRO_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F9A2.fn.lps_nodup k) :
    lpsNodupRC.Meets 0 (Kraken.Labels.label! "lps_nodup") :=
  lpsNodupRO_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F9.LpsNodup
