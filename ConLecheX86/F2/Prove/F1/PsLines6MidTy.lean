import ConLecheX86.F2.Prove.F1.PsLines6Cuts
import ConLecheX86.F2.Prove.F1.PsLines3Lem
import ConLecheX86.F2.Prove.F1.PsLines2MaskLoop

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
/-- The bytes before a type's number are the end of `,"type":`. -/
theorem pre_ty {Hd : List UInt8 → BinderInfoRec → Prop} {P : List UInt8} {bi : BinderInfoRec} {v1 : Nat} (h : NameOK Hd P bi v1) {L : List (BitVec 8)} {o : Nat}
    (hw : Win (bytesU L) o P) {n : Nat} (h6 : 6 ≤ n) (h8 : n ≤ 8) (hL : o + P.length ≤ L.length) :
    8 ≤ P.length ∧ (L.drop (o + P.length + n - 8)).take (8 - n) = preB n := by
  obtain ⟨P1, sN, v2, -, rfl, -⟩ := h
  have hl : (P1 ++ kName ++ sN ++ kType).length = (P1 ++ kName ++ sN).length + 8 := by rw [List.length_append]; rfl
  refine ⟨by omega, ?_⟩
  have key : ∀ i (hi : i < 8), ∃ hlt : o + ((P1 ++ kName ++ sN).length + i) < L.length, L[o + ((P1 ++ kName ++ sN).length + i)]'hlt = (kType[i]'hi).toBitVec := by
    intro i hi
    refine ⟨by omega, ?_⟩
    rw [win_byte hw (by omega) (by omega)]
    congr 1
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  have hp := preB_length (n := n) (by omega) h8
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop, hp]; omega
  · intro i h1 h2
    rw [hp] at h2
    rw [List.getElem_take, List.getElem_drop]
    obtain ⟨hlt, hk⟩ := key (n + i) (by omega)
    have e : o + (P1 ++ kName ++ sN ++ kType).length + n - 8 + i = o + ((P1 ++ kName ++ sN).length + (n + i)) := by omega
    simp only [e]
    rw [hk]
    have hn : n = 6 ∨ n = 7 ∨ n = 8 := by omega
    rcases hn with rfl | rfl | rfl
    · have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl <;> rfl
    · obtain rfl : i = 0 := by omega
      rfl
    · omega

/-- **A text put into the table of number texts**: the loop's state holds with it. -/
theorem LpStW.setNum {kw : List UInt8} {LG : LGT} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    {ks : List (BitVec 64)} {vs ms : List (BitVec 32)} (hst : RdSt LG p q.ids { g with kn := ks, vn := vs, mn := ms }) :
    LpStW kw LG room dc x t n j p q { g with kn := ks, vn := vs, mn := ms } s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, -⟩ := h.core
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, hst⟩, h.lt, h.win, h.rbx, h.r8, h.r9, h.r10, h.r11, h.top, h.due, h.last, h.low, h.cnt⟩

/-- The window's address: `rdx` stands 24 bytes before the number, `r10` holds the ids' digits less 8. -/
theorem lpAt_ty {x : LsArgs V (withTab W)} {j a n : Nat} {r r10 : BitVec 64} (h : r + 24#64 = lpAt x j a) (h10 : r10 = BitVec.ofNat 64 n - 8#64) (ha : 8 ≤ a) :
    r + r10 + 24#64 = lpAt x j (a + n - 8) := by
  have e : r + r10 + 24#64 = (r + 24#64) + r10 := by ac_rfl
  have e2 : BitVec.ofNat 64 (off x.ls j + a) + (BitVec.ofNat 64 n - 8#64) = BitVec.ofNat 64 (off x.ls j + (a + n - 8)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [e, h, h10]; simp only [lpAt]; rw [BitVec.add_assoc, e2]

section
variable {dc : Nat} {x : LsArgs V (withTab W)} {R : SepProp} {ra : Int64} {t : MachineData} {q : PImg V (withTab W)} {g : Rd} {r S : BitVec 64}

/-- The word that says how long a text the table takes. -/
theorem lp_lim (hS : S = t.regs.r14.toBitVec) : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g r)) (S + 2424888#64) .W64 g.lim := by
  subst hS
  exact MemRd.of_pts64 (by simp only [LoopMem, RdCells]; xent)

/-- The store of the mask beside a number's text. -/
theorem lm_num_wr {idx : BitVec 64} (hS : S = t.regs.r14.toBitVec) (hl : g.mn.length = 4096) (hb : idx.toNat < 4096) (v : BitVec 32) :
    X86WP.MemWr (Satisfies (LoopMem dc x R ra t q g r)) (S + idx * 4#64 + 3112960#64) .W32 v
      (Satisfies (LoopMem dc x R ra t q { g with mn := g.mn.set idx.toNat v } r)) := by
  subst hS; rw [loopMem_K, loopMem_K]; exact K_wr fun F => mk_num_wr (entails_refl _) hl hb

/-- **The three stores of a text into the table of number texts**: the text `w` in `rax`, the handle `v` in `edi`, the length `l` in `esi`, the place `i` in `rcx`. -/
theorem wpS_num3 {rest : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData} {i : Nat} {w : BitVec 64} {v l : BitVec 32}
    (hS : s.regs.r14.toBitVec = t.regs.r14.toBitVec) (hTA : RdTabAcc s.regs.r14.toBitVec) (hi : s.regs.rcx.toBitVec.toNat = i) (hi' : i < 4096)
    (hw : s.regs.rax.toBitVec = w) (hv : BitVec.setWidth 32 s.regs.rdi.toBitVec = v) (hl : BitVec.setWidth 32 s.regs.rsi.toBitVec = l)
    (hkn : g.kn.length = 4096) (hvn : g.vn.length = 8192)
    (h : wpS rest Q E s (Satisfies (LoopMem dc x R ra t q { g with kn := g.kn.set i w, vn := (g.vn.set (2 * i) v).set (2 * i + 1) l } r))) :
    wpS (⸨prog|
      movq %rax, 2097152(%r14,%rcx,8)
      movl %edi, 2129920(%r14,%rcx,8)
      movl %esi, 2129924(%r14,%rcx,8)⸩ ++ rest) Q E s (Satisfies (LoopMem dc x R ra t q g r)) := by
  subst hi hw hv hl
  have w1 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 2097152#64) 8 := tab_wrok hTA 2097152 8 (by omega) (by omega)
  have w2 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 2129920#64) 4 := tab_wrok hTA 2129920 4 (by omega) (by omega)
  have w3 : X86WP.WrOK (s.regs.r14.toBitVec + s.regs.rcx.toBitVec * 8#64 + 2129924#64) 4 := tab_wrok hTA 2129924 4 (by omega) (by omega)
  have m1 := num_put_key (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := g) (r := r) (idx := s.regs.rcx.toBitVec) (S := s.regs.r14.toBitVec) hS s.regs.rax.toBitVec (by omega)
  have m2 := num_put_val (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q) (g := { g with kn := g.kn.set s.regs.rcx.toBitVec.toNat s.regs.rax.toBitVec }) (r := r)
    (idx := s.regs.rcx.toBitVec) (S := s.regs.r14.toBitVec) hS (BitVec.setWidth 32 s.regs.rdi.toBitVec) (by show 2 * _ < g.vn.length; omega)
  have m3 := num_put_len (dc := dc) (x := x) (R := R) (ra := ra) (t := t) (q := q)
    (g := { g with kn := g.kn.set s.regs.rcx.toBitVec.toNat s.regs.rax.toBitVec, vn := g.vn.set (2 * s.regs.rcx.toBitVec.toNat) (BitVec.setWidth 32 s.regs.rdi.toBitVec) }) (r := r)
    (idx := s.regs.rcx.toBitVec) (S := s.regs.r14.toBitVec) hS (BitVec.setWidth 32 s.regs.rsi.toBitVec) (by show _ < (g.vn.set _ _).length; rw [List.length_set]; omega)
  show wpS (_ :: _ :: _ :: rest) Q E s _
  xstep 3
  exact h

end

end ConLecheX86.F2.Prove.F1.PsLines2
