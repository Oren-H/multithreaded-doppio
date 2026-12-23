import ConLecheX86.Prove.Pins.StrSpecC16
import ConLecheX86.Prove.Pins.Str
import ConLecheX86.Prove.F1.PsStrC16
import ConLecheX86Text.Checker3C16

open Kraken.X64

open Kraken.X64.Parser
open X86WP.Heap X86WP.Mech X86WP.Loop
open X86WP (XHost XInfixAt)

namespace ConLecheX86.Prove.Pins.StrC16

open ConLecheX86.Prove.F1
open ConLecheX86.Prove.F1.PsStr (clsBytes)
open ConLecheX86.Prove.F1.PsStrC16 (clsAddr)
open ConLecheX86.Prove.Pins.Str (code ro_split1 byte0_eq lineInv_drop1 strAt_of ro_rw_false wpS_open2 kept_trans
  any_frame3 drop3 wpS_rdw any_of)

set_option maxRecDepth 8192 in
/-- The capped cut's text holds `pn_str`'s block (`pn_str.s` is not one of the eight changed texts). -/
theorem code_eq_text : code = ConLecheX86.Text.Checker3C16.fn.pn_str := by rfl

variable [XHost]

/-- The stack below pn_str's return cell: its push of `rbx` and the call's return cell (ps_str: 0). -/
abbrev D : Nat := 16

inductive Cut | entry

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "pn_str"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ pnStrC.args x s ∧ pnStrC.acc x s ∧ StackAt 16 s.regs.rsp.toBitVec
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗ (cells x x.w0 x.w1 x.buf ∗ R))
  meas
    | .entry => fun _ => 0

/-- A return of `pn_str`: what the contract's outcome asks, from the result and the memory as the epilogue leaves
it (`r` the entry's `rsp`). -/
theorem str_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {r v : BitVec 64}
    (hr : t.regs.rsp.toBitVec = r) (hrsp : st.regs.rsp.toBitVec = r + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st) (hL1 : 1 ≤ x.L.length)
    (hres : StrAt x st.regs.rax.toBitVec st.regs.rdx.toBitVec)
    (hm : st.dmem ⊨ memRegion (r - 16#64) 8 ∗
      (((x.p + 1#64) ↦ᵣ x.L.drop 1 ∗ clsAddr ↦ᵣ clsBytes ∗ (x.S + 1616#64) ↦₆₄ᵣ x.base ∗
          (x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap ∗
          (x.S + 864#64) ↦₆₄* [x.p + 1#64, st.regs.rax.toBitVec] ∗ x.base ↦ₛ x.buf) ∗
        (r - 8#64) ↦₆₄ v ∗ r ↦₆₄ ra.toBitVec ∗ x.p ↦ᵣ x.L.take 1 ∗ R)) :
    pnStrC.Outcome D x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨by rw [hrsp, hr]; rfl, hdf, hsaved, sysv_ret_mem (by decide) ?_⟩, hkept, hres⟩
  have e : memRegion (r - BitVec.ofNat 64 D) D = memRegion (r - 16#64) 8 ∗ memRegion (r - 8#64) 8 := by
    rw [show D = 8 + 8 from rfl, memRegion_split (r - BitVec.ofNat 64 (8 + 8)) 8 8 (by decide)]
    rw [show r - BitVec.ofNat 64 (8 + 8) = r - 16#64 from rfl,
      show r - 16#64 + BitVec.ofNat 64 8 = r - 8#64 by bv_omega]
  rw [hr, e]
  simp only [pnStrC, cells]
  rw [ro_split1 x.p x.L hL1]
  xsep hm

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k)
    (hps : ConLecheX86.Prove.F1.PsStrC16.psStrC.Meets 0 (Kraken.Labels.label! "ps_str"))
    (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts x R ra t).Region (pnStrC.Outcome D x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hS, hLI, hbl, hcap, hpos⟩, ⟨hrL, hrc, hrb, hws, hwb, hrK⟩, hsr,
    hsw⟩ := hpre
  have hL1 : 1 ≤ x.L.length := by obtain ⟨⟨e, he, hlen⟩, -⟩ := hLI; omega
  simp only [cells] at hmem ⊢
  have r0 := rd_at (Q := (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 16 ∗
      (((x.p ↦ᵣ x.L) ∗ (clsAddr ↦ᵣ clsBytes) ∗ ((x.S + 1616#64) ↦₆₄ᵣ x.base) ∗
        ((x.S + 2176#64) ↦₆₄ᵣ BitVec.ofNat 64 x.cap) ∗
        ((x.S + 864#64) ↦₆₄* [x.w0, x.w1]) ∗ (x.base ↦ₛ x.buf)) ∗ R))
    (a := x.p) (L := x.L) (addr := s.regs.rdi.toBitVec) 0 .W8 (by xent) (by simp only [Width.bytes]; omega)
    (by rw [hdi]; simp)
  have hrL' : X86WP.RdOK s.regs.rdi.toBitVec x.L.length := hdi ▸ hrL
  have hws' : X86WP.WrOK (s.regs.r14.toBitVec + 864#64) 16 := hS ▸ hws
  xrun hk
  · xend
    exact Or.inr ⟨⟨Or.inr (Or.inr rfl), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, hdf, hkept⟩, hm.mono drop3⟩
  rename_i h34
  have h0 := byte0_eq hL1 h34
  rw [ro_split1 x.p x.L hL1]
  xcallHe hps with
    (⟨x.p + 1#64, x.L.drop 1, x.S + 864#64, x.w0, x.w1, x.S, x.base, x.buf, x.cap⟩ :
      ConLecheX86.Prove.F1.PsStrC16.StrArgs)
    (frame := F)
  case hd => decide
  case hmem =>
    simp only [ConLecheX86.Prove.F1.PsStrC16.psStrC, memRegion_zero]
    xnormt
    xent
  case hal =>
    show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0
    bv_omega
  case hdf => exact hdf
  case hargs =>
    exact ⟨by show s.regs.rdi.toBitVec + 1#64 = x.p + 1#64; rw [hdi],
      by show s.regs.r14.toBitVec + 864#64 = x.S + 864#64; rw [hS], hS, lineInv_drop1 hLI hL1 h0, hbl, hcap⟩
  case hacc =>
    refine ⟨?_, hrc, hrb, hws, hwb, hrK⟩
    show X86WP.RdOK (x.p + 1#64) (x.L.drop 1).length
    rw [List.length_drop]
    exact hrL.within (by rw [X86WP.bv_add_sub_cancel_left]; simp; omega)
  case hstk =>
    show X86WP.Mech.StackAt 0 (s.regs.rsp.toBitVec - 8#64 - 8#64)
    exact ⟨hsr.within (by bv_omega), hsw.within (by bv_omega)⟩
  case hend =>
    intro ra' a' s' hends hm'
    exact X86WP.Runs.done (Or.inl (Or.inr ⟨⟨hends.1, hends.2.1.trans hsaved.2.2.2.2.1,
      hends.2.2.1.trans hsaved.2.2.2.2.2, hends.2.2.2.1, kept_trans (s := s) hkept hends.2.2.2.2⟩,
      hm'.mono any_frame3⟩))
  case hret =>
    intro s' hres
    refine wpS_open2 (fun ptr buf' hφ => ?_)
    obtain ⟨n, str, hout, hwh⟩ := hφ
    rw [← hS]
    xnormt
    refine wpS_rdw (a := s.regs.r14.toBitVec + 864#64) (ws := [ptr, s'.regs.rax.toBitVec]) 0
      (addr := s.regs.r14.toBitVec + 864#64) (by xent) (by simp) (by simp) (fun r1 => ?_)
    simp only [List.getD_cons_zero] at r1
    xrun hk
    ·
      xend
      exact Or.inr ⟨⟨Or.inr (Or.inr rfl), hsaved.2.2.2.2.1, hsaved.2.2.2.2.2, rfl,
        hkept⟩, any_of (by xent) hm⟩
    ·
      rename_i hpe
      rw [hdi] at hpe
      have hL9 : (x.L.drop 1) ≠ [] := by
        obtain ⟨⟨e, he, hlen⟩, -⟩ := hLI
        intro hn
        have := congrArg List.length hn
        simp only [List.length_drop, List.length_nil] at this
        have he0 : e ≠ 0 := by
          rintro rfl
          rw [List.getElem?_eq_getElem hL1, h0] at he
          exact absurd (Option.some.inj he) (by decide)
        omega
      rcases hwh with ⟨hp, hb, hn, hnb, hby⟩ | ⟨hp, hbl', -, -⟩
      · change ptr = x.p + 1#64 at hp
        change buf' = x.buf at hb
        subst hb
        subst hp
        xend
        rw [hS] at hm
        exact str_ret (r := s.regs.rsp.toBitVec) (by rw [hsp]) rfl rfl hsaved hkept hL1
          (strAt_of (x := x.toArgs) (sl := x.S + 864#64) (w0 := x.w0) (w1 := x.w1) hL1 h0 hout hnb hby) hm
      · change ptr = x.base at hp
        change buf'.length = x.cap at hbl'
        xend
        exfalso
        exact ro_rw_false (B := buf') (hpe.symm.trans hp) hL9
          (by intro e; rw [e, List.length_nil] at hbl'; omega) (hm.mono (by xent))

/-- **`pn_str` meets `StrC16.pnStrC`** on every host that holds its code, at every placement `k`, when the code at
`ps_str` meets the capped contract `PsStrC16.psStrC` with reservation 0. -/
theorem pn_str_meets_code {k : Nat} (hk : XInfixAt code k)
    (hps : ConLecheX86.Prove.F1.PsStrC16.psStrC.Meets 0 (Kraken.Labels.label! "ps_str")) :
    pnStrC.Meets D (Kraken.Labels.label! "pn_str") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by decide) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (cuts x R ra t).runs_label (fun | .entry => r_entry hk hps x R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hal, hargs, hacc, hstk⟩ hmem

theorem pn_str_meets {k : Nat}
    (hps : ConLecheX86.Prove.F1.PsStrC16.psStrC.Meets 0 (Kraken.Labels.label! "ps_str"))
    (hk : XInfixAt ConLecheX86.Text.Checker3C16.fn.pn_str k) : pnStrC.Meets D (Kraken.Labels.label! "pn_str") :=
  pn_str_meets_code (code_eq_text ▸ hk) hps

end ConLecheX86.Prove.Pins.StrC16
