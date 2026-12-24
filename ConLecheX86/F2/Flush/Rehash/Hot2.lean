import ConLecheX86.F2.Flush.Rehash.PadBin
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.FlushCone.Prove.Cap16.RehashW3Key

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-- The key the text builds from two units (`shlq $32` of the high unit, `orq` of the low unit) is their append. -/
theorem key_eq_append (a b : BitVec 32) :
    (BitVec.setWidth 64 b <<< 32 ||| BitVec.setWidth 64 a) = b ++ a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have ha := a.isLt
  have hb := b.isLt
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]
  rw [Nat.mod_eq_of_lt]
  rw [Nat.shiftLeft_eq]
  have : b.toNat * 2 ^ 32 < 2 ^ 64 := by
    have : b.toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hb (by decide)
    simpa using this
  exact this

theorem append_ofNat_pack {f a : Nat} (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) :
    (BitVec.ofNat 32 a ++ BitVec.ofNat 32 f) = pack f a := by
  unfold pack
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.ofNat 32 f).isLt, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  have h2 : a * 2 ^ 32 < 2 ^ 64 := by
    have : a * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right ha (by decide)
    simpa using this
  rw [Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]
  omega

theorem hotKey2_eq (img : StoreImg2) (h : Nat) :
    hotKey2 img h = img.us.getD (h + 2) 0 ++ img.us.getD (h + 1) 0 := rfl

/-- A tag 5, 6 or 7 node is a 12-byte node. -/
theorem small_of_tag {v : Node} (h : tagOf v = 5 ∨ tagOf v = 6 ∨ tagOf v = 7) : v.small = true := by
  cases v with
  | e e => cases e <;> simp [tagOf, Node.small] at h ⊢
  | l l => cases l <;> simp [tagOf] at h
  | ls us => simp [tagOf] at h
  | n n => cases n <;> simp [tagOf] at h
  | s y => simp [tagOf] at h
  | bs y => simp [tagOf] at h

/-- **The application node's key is the two units the arm reads** (`FieldsOK2`, children below `2 ^ 32`). -/
theorem keyApp_of_fields2 {us : List (BitVec 32)} {h : Nat} {v : Node} (ht : tagOf v = 5)
    (hf : FieldsOK2 us h v) (hb : ∀ c ∈ v.kids, c < 2 ^ 32) :
    keyApp v = some (us.getD (h + 2) 0 ++ us.getD (h + 1) 0) := by
  obtain ⟨f, a, rfl⟩ : ∃ f a, v = .e (.app f a) := by
    cases v with
    | e e =>
      cases e <;>
        first
          | exact ⟨_, _, rfl⟩
          | (simp only [tagOf] at ht <;> exact absurd ht (by omega))
    | l l => cases l <;> simp only [tagOf] at ht <;> exact absurd ht (by omega)
    | ls us => simp only [tagOf] at ht; exact absurd ht (by omega)
    | n nn => cases nn <;> simp only [tagOf] at ht <;> exact absurd ht (by omega)
    | s y => simp only [tagOf] at ht; exact absurd ht (by omega)
    | bs y => simp only [tagOf] at ht; exact absurd ht (by omega)
  simp only [FieldsOK2] at hf
  simp only [keyApp]
  rw [hf.1, hf.2, append_ofNat_pack (hb f (by simp [Node.kids])) (hb a (by simp [Node.kids]))]

/-- **The lambda node's key is the two units the arm reads** (`FieldsOK2`, children below `2 ^ 32`). -/
theorem keyLam_of_fields2 {us : List (BitVec 32)} {h : Nat} {v : Node} (ht : tagOf v = 6)
    (hf : FieldsOK2 us h v) (hb : ∀ c ∈ v.kids, c < 2 ^ 32) :
    keyLam v = some (us.getD (h + 2) 0 ++ us.getD (h + 1) 0) := by
  obtain ⟨f, a, rfl⟩ : ∃ f a, v = .e (.lam f a) := by
    cases v with
    | e e =>
      cases e <;>
        first
          | exact ⟨_, _, rfl⟩
          | (simp only [tagOf] at ht <;> exact absurd ht (by omega))
    | l l => cases l <;> simp only [tagOf] at ht <;> exact absurd ht (by omega)
    | ls us => simp only [tagOf] at ht; exact absurd ht (by omega)
    | n nn => cases nn <;> simp only [tagOf] at ht <;> exact absurd ht (by omega)
    | s y => simp only [tagOf] at ht; exact absurd ht (by omega)
    | bs y => simp only [tagOf] at ht; exact absurd ht (by omega)
  simp only [FieldsOK2] at hf
  simp only [keyLam]
  rw [hf.1, hf.2, append_ofNat_pack (hb f (by simp [Node.kids])) (hb a (by simp [Node.kids]))]

/-- **The pi node's key is the two units the arm reads** (`FieldsOK2`, children below `2 ^ 32`). -/
theorem keyPi_of_fields2 {us : List (BitVec 32)} {h : Nat} {v : Node} (ht : tagOf v = 7)
    (hf : FieldsOK2 us h v) (hb : ∀ c ∈ v.kids, c < 2 ^ 32) :
    keyPi v = some (us.getD (h + 2) 0 ++ us.getD (h + 1) 0) := by
  obtain ⟨f, a, rfl⟩ : ∃ f a, v = .e (.forallE f a) := by
    cases v with
    | e e =>
      cases e <;>
        first
          | exact ⟨_, _, rfl⟩
          | (simp only [tagOf] at ht <;> exact absurd ht (by omega))
    | l l => cases l <;> simp only [tagOf] at ht <;> exact absurd ht (by omega)
    | ls us => simp only [tagOf] at ht; exact absurd ht (by omega)
    | n nn => cases nn <;> simp only [tagOf] at ht <;> exact absurd ht (by omega)
    | s y => simp only [tagOf] at ht; exact absurd ht (by omega)
    | bs y => simp only [tagOf] at ht; exact absurd ht (by omega)
  simp only [FieldsOK2] at hf
  simp only [keyPi]
  rw [hf.1, hf.2, append_ofNat_pack (hb f (by simp [Node.kids])) (hb a (by simp [Node.kids]))]

/-- The walk along the places of T_APP fits in an arm's room. -/
theorem seq_room4 {t : HotImg} (h : t.n ≤ 2 ^ 31) : ConLecheX86.Hand.Prove.Store.HotSeq.seqLen4 t - 0 < MF + 2 := by
  unfold ConLecheX86.Hand.Prove.Store.HotSeq.seqLen4 MF MH
  omega

theorem seq_room {t : HotImg} (h : t.n ≤ 2 ^ 31) : ConLecheX86.Hand.Prove.Store.HotSeq.seqLen t - 0 < MF + 2 := by
  unfold ConLecheX86.Hand.Prove.Store.HotSeq.seqLen MF MH
  omega

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- **The application arm**: the key from units `h + 1`, `h + 2` goes to tapp's home slot. -/
theorem r_app {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.app img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnrc, hnb⟩, hrsi, ht⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, -⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have hspan := hok.1.wf2.span h entv hentv
  have hsm : v.small = true := small_of_tag (Or.inl ht)
  have hu3 : v.units = 3 := units_small hsm
  have hu3' : entv.node.units = 3 := by rw [hnodev]; exact hu3
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hcap : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have h2lt : h + 2 < img.us.length := by ((try simp only [Handle] at *); omega)
  have hj2 : s.regs.rdi.toBitVec.toNat + 2 < img.us.length := by rw [hrdi]; exact h2lt
  have hj1 : s.regs.rdi.toBitVec.toNat + 1 < img.us.length := by rw [hrdi]; omega
  have hlgp : 1 ≤ img.tapp.lg := hinv.tables.tapp.lg_pos
  have hlgl : img.tapp.lg ≤ 56 := hinv.tables.tapp.lg_le
  have hfields : FieldsOK2 img.us h v := by
    have hfv := (hinv.arena_at entv hentv).2
    rwa [hnodev] at hfv
  have hkids : ∀ c ∈ v.kids, c < 2 ^ 32 := by
    intro c hc
    have h1 := Store.WF.kids_lt hok.1.wf hv c hc
    ((try simp only [Handle] at *); omega)
  simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  xrun hk
  xcut (Cut2.aprobe img g h 3 0 v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, hv, hu3, hlt,
      { rax := ?_, r11 := ?_, rsi := hrsi, rcx := ?_, r10 := ?_, key := ?_, apart := hnb,
        miss := fun e he => absurd he (Nat.not_lt_zero e) }⟩
    · have hfst := hinv.tables.tapp.bytes_step (hinv.tables.tapp.first_step (hotKey2 img h))
      first
        | (rw [← hfst, hotKey2_eq, key_eq_append, hrdi]; rfl)
        | (simp only [BitVec.zero_add, BitVec.add_zero]
           rw [← hfst, hotKey2_eq, key_eq_append, hrdi]
           rfl)
    · rfl
    · show BitVec.setWidth 32 260#64 = ConLecheX86.Hand.Prove.Store.HotSeq.left4 0
      decide
    · show u64At img.us _ = u64At img.us _
      rw [hrdi]
    · rw [hotKey2_eq]; exact keyApp_of_fields2 ht hfields hkids
  · simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
    xsep hm
  · exact room_lt (seq_room4 hinv.tables.tapp.n_le)

set_option maxHeartbeats 4000000 in
/-- **The lambda arm**: the key from units `h + 1`, `h + 2` goes to tlam's home slot. -/
theorem r_lam {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.lam img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnrc, hnb⟩, hrsi, ht⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, -⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have hspan := hok.1.wf2.span h entv hentv
  have hsm : v.small = true := small_of_tag (Or.inr (Or.inl ht))
  have hu3 : v.units = 3 := units_small hsm
  have hu3' : entv.node.units = 3 := by rw [hnodev]; exact hu3
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hcap : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have h2lt : h + 2 < img.us.length := by ((try simp only [Handle] at *); omega)
  have hj2 : s.regs.rdi.toBitVec.toNat + 2 < img.us.length := by rw [hrdi]; exact h2lt
  have hj1 : s.regs.rdi.toBitVec.toNat + 1 < img.us.length := by rw [hrdi]; omega
  have hlgp : 1 ≤ img.tlam.lg := hinv.tables.tlam.lg_pos
  have hlgl : img.tlam.lg ≤ 56 := hinv.tables.tlam.lg_le
  have hfields : FieldsOK2 img.us h v := by
    have hfv := (hinv.arena_at entv hentv).2
    rwa [hnodev] at hfv
  have hkids : ∀ c ∈ v.kids, c < 2 ^ 32 := by
    intro c hc
    have h1 := Store.WF.kids_lt hok.1.wf hv c hc
    ((try simp only [Handle] at *); omega)
  simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  xrun hk
  xcut (Cut2.lprobe img g h 3 0 v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, hv, hu3, hlt,
      { rax := ?_, r11 := ?_, rsi := hrsi, rcx := ?_, r10 := ?_, key := ?_, apart := hnb,
        miss := fun e he => absurd he (Nat.not_lt_zero e) }⟩
    · have hfst := hinv.tables.tlam.bytes_step (hinv.tables.tlam.first_bin (hotKey2 img h))
      rw [← hfst, hotKey2_eq, key_eq_append, hrdi]
      rfl
    · rfl
    · show BitVec.setWidth 32 520#64 = ConLecheX86.Hand.Prove.Store.HotSeq.left 0
      decide
    · rw [hotKey2_eq, key_eq_append, hrdi]
      first | rfl | exact BitVec.mul_comm _ _
    · rw [hotKey2_eq]; exact keyLam_of_fields2 ht hfields hkids
  · simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
    xsep hm
  · exact room_lt (seq_room hinv.tables.tlam.n_le)

set_option maxHeartbeats 4000000 in
/-- **The pi arm**: the key from units `h + 1`, `h + 2` goes to tpi's home slot. -/
theorem r_pi {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.pi img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnrc, hnb⟩, hrsi, ht⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, -⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have hspan := hok.1.wf2.span h entv hentv
  have hsm : v.small = true := small_of_tag (Or.inr (Or.inr ht))
  have hu3 : v.units = 3 := units_small hsm
  have hu3' : entv.node.units = 3 := by rw [hnodev]; exact hu3
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hcap : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have h2lt : h + 2 < img.us.length := by ((try simp only [Handle] at *); omega)
  have hj2 : s.regs.rdi.toBitVec.toNat + 2 < img.us.length := by rw [hrdi]; exact h2lt
  have hj1 : s.regs.rdi.toBitVec.toNat + 1 < img.us.length := by rw [hrdi]; omega
  have hlgp : 1 ≤ img.tpi.lg := hinv.tables.tpi.lg_pos
  have hlgl : img.tpi.lg ≤ 56 := hinv.tables.tpi.lg_le
  have hfields : FieldsOK2 img.us h v := by
    have hfv := (hinv.arena_at entv hentv).2
    rwa [hnodev] at hfv
  have hkids : ∀ c ∈ v.kids, c < 2 ^ 32 := by
    intro c hc
    have h1 := Store.WF.kids_lt hok.1.wf hv c hc
    ((try simp only [Handle] at *); omega)
  simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
  xrun hk
  xcut (Cut2.pprobe img g h 3 0 v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, hv, hu3, hlt,
      { rax := ?_, r11 := ?_, rsi := hrsi, rcx := ?_, r10 := ?_, key := ?_, apart := hnb,
        miss := fun e he => absurd he (Nat.not_lt_zero e) }⟩
    · have hfst := hinv.tables.tpi.bytes_step (hinv.tables.tpi.first_bin (hotKey2 img h))
      rw [← hfst, hotKey2_eq, key_eq_append, hrdi]
      rfl
    · rfl
    · show BitVec.setWidth 32 520#64 = ConLecheX86.Hand.Prove.Store.HotSeq.left 0
      decide
    · rw [hotKey2_eq, key_eq_append, hrdi]
      first | rfl | exact BitVec.mul_comm _ _
    · rw [hotKey2_eq]; exact keyPi_of_fields2 ht hfields hkids
  · simp only [cutCells2, StoreCells2, HotCellsLam2, HotCellsPi2, HotCellsApp2, HotCells]
    xsep hm
  · exact room_lt (seq_room hinv.tables.tpi.n_le)

end ConLecheX86.F2.Flush.Rehash
