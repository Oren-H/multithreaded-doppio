import ConLecheX86.Prove.F1.Line
import AsmRead

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Prove.F1.SkipWs

open ConLecheX86.Prove.F1

def b0 : Program := ⸨prog|
ps_skip_ws:
  movq %rdi, %rdx⸩

def b2 : Program := ⸨prog|
ps_skip_ws__next:
  addq $1, %rdx
  jmp ps_skip_ws__test⸩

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

end ConLecheX86.Prove.F1.SkipWs
