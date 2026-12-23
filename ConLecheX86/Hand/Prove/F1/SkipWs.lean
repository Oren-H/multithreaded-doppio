import ConLecheX86Text.Version14
import ConLecheX86.Prove.F1.SkipWs
import ConLecheX86Text.F2

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop

namespace ConLecheX86.Hand.Prove.F1.SkipWs

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.SkipWs hiding b1 code r_loop r_entry skipWs_meets_code code_eq_text ps_skip_ws_meets

def b1 : Program := ⸨prog|
ps_skip_ws__test:
  movzbl (%rdx), %eax
  cmpl $32, %eax
  ja ps_skip_ws__done
  je ps_skip_ws__next
  cmpl $9, %eax
  je ps_skip_ws__next
  cmpl $13, %eax
  je ps_skip_ws__next⸩

def b1d : Program := ⸨prog|
ps_skip_ws__done:
  retq⸩

def code : Program := b0 ++ b1 ++ b1d ++ b2

/-- A byte above 32 (unsigned) is not a whitespace byte. -/
theorem not_ws_of_ult {L : List (BitVec 8)} {off : Nat} (h : off < L.length)
    (hgt : (32#32).ult (BitVec.setWidth 32 (wordOfBytes .W8 ((L.drop off).take 1))) = true) :
    ¬ IsWsB (L[off]'h) := by
  have hn := byte32_toNat (L := L) h
  rw [BitVec.ult, decide_eq_true_eq, hn] at hgt
  rintro (hc | hc | hc) <;> (rw [hc] at hgt; simp at hgt)

variable [XHost]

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
  all_goals
    first
    | (rename_i hb
       have hw : IsWsB x.L[i] := by
         first
           | exact Or.inl (byte_eq_of hi (by omega) hb)
           | exact Or.inr (Or.inl (byte_eq_of hi (by omega) hb))
           | exact Or.inr (Or.inr (byte_eq_of hi (by omega) hb))
       obtain ⟨hn, hd⟩ := next hw
       xcut .loop
       · exact hn
       · exact hm
       · exact hd)
    | (have hnot : ¬ IsWsB x.L[i] := by
         first
           | (rename_i hgt
              exact not_ws_of_ult hi hgt)
           | (rename_i h32 h9 h13
              rintro (h | h | h)
              · exact byte_ne_of hi (by omega) h32 h
              · exact byte_ne_of hi (by omega) h9 h
              · exact byte_ne_of hi (by omega) h13 h)
       xend
       rw [hsp] at hm
       refine sw_ret (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept ?_ hm
       have hr := ws_res hi hws hnot
       have hax : BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((x.L.drop i).take 1))) =
           BitVec.ofNat 64 (x.L[i]).toNat := by
         apply BitVec.eq_of_toNat_eq; rw [byte64_toNat hi, BitVec.toNat_ofNat]; have := x.L[i].isLt; omega
       show WsRes x (BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((x.L.drop i).take 1)))) s.regs.rdx.toBitVec
       rw [hax, hdx]; exact hr)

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
theorem code_eq_text : code = ConLecheX86.Text.Version14.fn.ps_skip_ws := by rfl

/-- **`ps_skip_ws`, the pinned text.** The code the reader reads from the pinned text of `ps_skip_ws`, placed anywhere in any host program, meets `skipWsC`: for every cursor `p` and bytes `L` with
the line invariant, every caller's frame and return address, the call returns with the System V registers kept,
memory unchanged, `rdx = p + k`, `rax = L[k]`, no LF among the `k` bytes, and the line from `k` on equal to
con-leche's `Json.skipWs` of the line. -/
theorem ps_skip_ws_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.Version14.fn.ps_skip_ws k) :
    skipWsC.Meets 0 (Kraken.Labels.label! "ps_skip_ws") :=
  skipWs_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Hand.Prove.F1.SkipWs
