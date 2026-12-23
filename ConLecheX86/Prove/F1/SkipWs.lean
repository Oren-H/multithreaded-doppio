import ConLecheX86.Prove.F1.Line
import ConLecheX86Text.F1Leaf2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.SkipWs

open ConLecheX86.Prove.F1

def b0 : Program := ⸨prog|
ps_skip_ws:
  movq %rdi, %rdx⸩

def b1 : Program := ⸨prog|
ps_skip_ws__test:
  movzbl (%rdx), %eax
  cmpl $32, %eax
  je ps_skip_ws__next
  cmpl $9, %eax
  je ps_skip_ws__next
  cmpl $13, %eax
  je ps_skip_ws__next
  retq⸩

def b2 : Program := ⸨prog|
ps_skip_ws__next:
  addq $1, %rdx
  jmp ps_skip_ws__test⸩

def code : Program := b0 ++ b1 ++ b2

/-- A whitespace byte of the line scanner (con-leche's `isWs`: space, tab, carriage return). -/
def IsWsB (c : BitVec 8) : Prop := c = 0x20#8 ∨ c = 0x09#8 ∨ c = 0x0D#8

/-- What the return of `ps_skip_ws` gives: `rdx = p + k`, `rax = L[k]`, the line from `k` on is the line with its
leading whitespace skipped (con-leche's `Json.skipWs`), and no LF among the `k` bytes. -/
def WsRes (x : LineArgs) (rax rdx : BitVec 64) : Prop :=
  ∃ k, ∃ hk : k < x.L.length, rdx = x.p + BitVec.ofNat 64 k ∧ rax = BitVec.ofNat 64 (x.L[k]).toNat ∧
    0x0A#8 ∉ x.L.take k ∧ (line x.L).drop k = ConLeche.Json.skipWs (line x.L)

/-! ## The value side -/

theorem isWs_json_of {c : BitVec 8} (h : IsWsB c) : ConLeche.Json.isWs (UInt8.ofBitVec c) = true := by
  rcases h with rfl | rfl | rfl <;> decide

theorem not_isWs_json_of {c : BitVec 8} (h : ¬ IsWsB c) (h10 : c ≠ 0x0A#8) :
    ConLeche.Json.isWs (UInt8.ofBitVec c) = false := by
  simp only [ConLeche.Json.isWs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  simp only [IsWsB, not_or] at h
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro he <;> have := congrArg UInt8.toBitVec he <;> simp_all

theorem ws_ne_lf {c : BitVec 8} (h : IsWsB c) : c ≠ 0x0A#8 := by
  rcases h with rfl | rfl | rfl <;> decide

theorem dropWhile_ws {l r : List UInt8} (h : ∀ c ∈ l, ConLeche.Json.isWs c = true) :
    (l ++ r).dropWhile ConLeche.Json.isWs = r.dropWhile ConLeche.Json.isWs := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.cons_append, List.dropWhile_cons, h a (by simp), ↓reduceIte]
    exact ih (fun c hc => h c (by simp [hc]))

theorem not_lf_take {L : List (BitVec 8)} {k : Nat} (hk : k ≤ L.length)
    (hws : ∀ j (hj : j < k), IsWsB (L[j]'(by omega))) : 0x0A#8 ∉ L.take k := by
  intro hm
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
  simp only [List.length_take] at hj
  rw [List.getElem_take] at he
  exact ws_ne_lf (hws j (by omega)) he

theorem ws_res {x : LineArgs} {k : Nat} (hk : k < x.L.length)
    (hws : ∀ j (hj : j < k), IsWsB (x.L[j]'(by omega))) (hnot : ¬ IsWsB x.L[k]) :
    WsRes x (BitVec.ofNat 64 (x.L[k]).toNat) (x.p + BitVec.ofNat 64 k) := by
  refine ⟨k, hk, rfl, rfl, not_lf_take (by omega) hws, ?_⟩
  have hnl : ∀ j (hj : j < k), x.L[j]'(by omega) ≠ 0x0A#8 := fun j hj => ws_ne_lf (hws j hj)
  have hl := line_drop (L := x.L) (k := k) (by omega) hnl
  have hlen : (bytesU (x.L.take k)).length = k := by
    rw [bytesU_length, List.length_take]; omega
  have hall : ∀ c ∈ bytesU (x.L.take k), ConLeche.Json.isWs c = true := by
    intro c hc
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hc
    rw [hlen] at hj
    rw [← he]
    simp only [bytesU, List.getElem_map, List.getElem_take]
    exact isWs_json_of (hws j hj)
  rw [hl, List.drop_left' hlen, ConLeche.Json.skipWs, dropWhile_ws hall]
  by_cases h10 : x.L[k] = 0x0A#8
  · rw [line_of_lf hk h10]; rfl
  · rw [line_of_ne hk h10, List.dropWhile_cons, not_isWs_json_of hnot h10]
    rfl

variable [XHost]

def skipWsC : Contract LineArgs where
  pre x _ := x.p ↦ᵣ x.L
  args x t := t.regs.rdi.toBitVec = x.p ∧ LineInv x.L
  post x _ _ := x.p ↦ᵣ x.L
  res x _ s := WsRes x s.regs.rax.toBitVec s.regs.rdx.toBitVec
  ends _ _ _ _ := False
  acc x _ := X86WP.RdOK x.p x.L.length

inductive Cut | entry | loop

/-- The loop's registers at `ps_skip_ws__test`: `rdx = p + k`, every byte before it whitespace. -/
def LoopRegs (x : LineArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
    s.regs.rdi.toBitVec = x.p ∧ LineInv x.L ∧
    X86WP.RdOK x.p x.L.length ∧ X86WP.RdOK s.regs.rsp.toBitVec 8 ∧
    ∃ k, ∃ _ : k < x.L.length, s.regs.rdx.toBitVec = x.p + BitVec.ofNat 64 k ∧
      ∀ j (hj : j < k), IsWsB (x.L[j]'(by omega))

/-- The loop's measure: the bytes of `L` from `rdx` on. -/
def dist (x : LineArgs) (s : MachineData) : Nat :=
  x.L.length - (s.regs.rdx.toBitVec - x.p).toNat

def cuts (x : LineArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "ps_skip_ws" | .loop => "ps_skip_ws__test"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        skipWsC.args x s ∧ skipWsC.acc x s ∧ X86WP.RdOK s.regs.rsp.toBitVec 8
    | .loop => fun s => LoopRegs x t s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (skipWsC.pre x t.noMem ∗ R))
    | .loop => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((x.p ↦ᵣ x.L) ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .loop => fun s => dist x s

/-- A return of `ps_skip_ws`: what the contract's outcome asks, from the result and the memory. -/
theorem sw_ret {x : LineArgs} {R : SepProp} {ra : Int64} {t st : MachineData}
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : WsRes x st.regs.rax.toBitVec st.regs.rdx.toBitVec)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion t.regs.rsp.toBitVec 0 ∗
      ((x.p ↦ᵣ x.L) ∗ R)) :
    skipWsC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, hres⟩
  apply sysv_ret_mem (by omega)
  simp only [skipWsC, BitVec.sub_zero]
  exact SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.entails_refl _)) hm

theorem r_loop {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (skipWsC.Outcome 0 x R ra t) .loop := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, ⟨⟨e, he, hlen⟩, hL64⟩, hrL, hrS, i, hi, hdx, hws⟩ := hpre
  have r0 := rd_at (Q := s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec ∗ memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
      ((x.p ↦ᵣ x.L) ∗ R)) (addr := s.regs.rdx.toBitVec) i .W8 (by xent)
    (by simp only [Width.bytes]; omega) hdx
  have hdist : (s.regs.rdx.toBitVec - x.p).toNat = i := by rw [hdx]; exact off_toNat (by omega)
  have hrd : X86WP.RdOK s.regs.rdx.toBitVec 1 := X86WP.RdOK.within hrL (by omega)
  have next : IsWsB x.L[i] → LoopRegs x t { s with regs := { s.regs with rdx := { toBitVec := s.regs.rdx.toBitVec + 1#64 } } } ∧
      x.L.length - (s.regs.rdx.toBitVec + 1#64 - x.p).toNat < x.L.length - (s.regs.rdx.toBitVec - x.p).toNat := by
    intro hw
    have hie : i < e := lt_lf he hi (fun j hj => by
      rcases Nat.lt_or_eq_of_le hj with h | h
      · exact ws_ne_lf (hws j h)
      · subst h; exact ws_ne_lf hw)
    have h1 : s.regs.rdx.toBitVec + 1#64 = x.p + BitVec.ofNat 64 (i + 1) := by
      rw [hdx, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
    refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, ⟨⟨e, he, hlen⟩, hL64⟩, hrL, hrS, i + 1, by omega, h1, fun j hj => ?_⟩, ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
      · exact hws j h
      · subst h; exact hw
    · rw [h1, off_toNat (by omega), hdist]; omega
  xrun hk
  ·
    rename_i h32 h9 h13
    xend
    rw [hsp] at hm
    refine sw_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
    have hnot : ¬ IsWsB x.L[i] := by
      rintro (h | h | h)
      · exact byte_ne_of hi (by omega) h32 h
      · exact byte_ne_of hi (by omega) h9 h
      · exact byte_ne_of hi (by omega) h13 h
    have hr := ws_res hi hws hnot
    have hax : BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((x.L.drop i).take 1))) =
        BitVec.ofNat 64 (x.L[i]).toNat := by
      apply BitVec.eq_of_toNat_eq; rw [byte64_toNat hi, BitVec.toNat_ofNat]; have := x.L[i].isLt; omega
    show WsRes x (BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((x.L.drop i).take 1)))) s.regs.rdx.toBitVec
    rw [hax, hdx]; exact hr
  all_goals
    rename_i hb
    have hw : IsWsB x.L[i] := by
      first
        | exact Or.inl (byte_eq_of hi (by omega) hb)
        | exact Or.inr (Or.inl (byte_eq_of hi (by omega) hb))
        | exact Or.inr (Or.inr (byte_eq_of hi (by omega) hb))
    obtain ⟨hn, hd⟩ := next hw
    xcut .loop
    · exact hn
    · exact hm
    · exact hd

theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : LineArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (skipWsC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hdi, hinv⟩, hrL, hrS⟩ := hpre
  have hinv' := hinv
  obtain ⟨⟨e, he, hlen⟩, hL64⟩ := hinv'
  xrun hk
  xcut .loop
  · exact ⟨hsp, hsaved, hdf, hkept, hdi, hinv, hrL, hrS, 0, by omega, by rw [hdi]; simp, fun j hj => absurd hj (by omega)⟩
  · simp only [skipWsC] at hm
    exact hm
  · show x.L.length - (s.regs.rdi.toBitVec - x.p).toNat < 2 ^ 64
    omega

/-- **`ps_skip_ws` meets its contract** on every host that holds its code, at every placement `k`. -/
theorem skipWs_meets_code {k : Nat} (hk : XInfixAt code k) :
    skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t | .loop => r_loop hk x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hargs, hacc, hstk.ret (by decide)⟩
    hmem

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.F1Leaf2.fn.ps_skip_ws := by rfl

/-- **`ps_skip_ws`, the pinned text.** The code the reader reads from the pinned text of `ps_skip_ws`, placed anywhere in any host program, meets `skipWsC`: for every cursor `p` and bytes `L` with
the line invariant, every caller's frame and return address, the call returns with the System V registers kept,
memory unchanged, `rdx = p + k`, `rax = L[k]`, no LF among the `k` bytes, and the line from `k` on equal to
con-leche's `Json.skipWs` of the line. -/
theorem ps_skip_ws_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.F1Leaf2.fn.ps_skip_ws k) :
    skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") :=
  skipWs_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.F1.SkipWs
