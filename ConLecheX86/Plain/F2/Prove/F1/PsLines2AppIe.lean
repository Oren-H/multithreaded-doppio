import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppTop
import ConLecheX86.Plain.F2.Prove.F1.PsLines2AppOld

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie
  win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off win_line)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The addresses behind the function's id: `rdx + r10 + c` is `n + c - 8` bytes behind it. -/
theorem AHit_adr {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData}
    {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {P : List UInt8} {s : MachineData} {n : Nat} (hF : Ln LG room dc x t j p q g P s)
    (hn3 : 3 ≤ n) (hn9 : n ≤ 9) (hoff : g.off = BitVec.ofInt 32 ((n : Int) - 8))
    (hdx : s.regs.rdx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls j + P.length)) :
    (∀ c : Nat, 8 ≤ c → s.regs.rdx.toBitVec + s.regs.r10.toBitVec + BitVec.ofNat 64 c =
      x.base + BitVec.ofNat 64 (off x.ls j + P.length + (n + c - 8))) ∧
    s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 7#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + (n - 1)) := by
  have h10 := hF.r10
  have hS : ∀ c : Nat, 8 ≤ c → s.regs.rdx.toBitVec + s.regs.r10.toBitVec + BitVec.ofNat 64 c =
      x.base + BitVec.ofNat 64 (off x.ls j + P.length + (n + c - 8)) := by
    intro c hc
    obtain ⟨c', rfl⟩ : ∃ c', c = 8 + c' := ⟨c - 8, by omega⟩
    have e0 : BitVec.ofNat 64 (8 + c') = 8#64 + BitVec.ofNat 64 c' := by rw [BitVec.ofNat_add]
    have e1 : ∀ y : BitVec 64, y + (BitVec.ofNat 64 n - 8#64) + (8#64 + BitVec.ofNat 64 c') = y + (BitVec.ofNat 64 n + BitVec.ofNat 64 c') := by
      intro y; generalize BitVec.ofNat 64 n = N; generalize BitVec.ofNat 64 c' = C; bv_omega
    rw [h10, hoff, sext_off hn3 hn9, hdx, e0, e1, BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2; omega
  have hS7 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 7#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + (n - 1)) := by
    rw [h10, hoff, sext_off hn3 hn9, hdx]
    have e1 : ∀ y : BitVec 64, y + (BitVec.ofNat 64 n - 8#64) + 7#64 = y + (BitVec.ofNat 64 n - 1#64) := by
      intro y; generalize BitVec.ofNat 64 n = N; bv_omega
    have e2 : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [e1, e2, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact ⟨hS, hS7⟩

omit [XHost] in
theorem ieW_inj {a b : BitVec 8} (h : ieW a = ieW b) : a = b := by
  have h1 : byteAt (ieW a) 7 = a.toNat := byteAt_wob rfl (by decide)
  have h2 : byteAt (ieW b) 7 = b.toNat := byteAt_wob rfl (by decide)
  apply BitVec.eq_of_toNat_eq; rw [← h1, h, h2]

omit [XHost] in
/-- **The two compares cannot hold when nothing is known**: a hit shows a live image. -/
theorem PredSt.live_of {N : Nat} {r12 r13 : BitVec 64} {g : Rd} (h : PredSt N r12 r13 g.off g.ie g.fn) {L : List (BitVec 8)} {o n : Nat} {d1 : BitVec 8}
    (ho : 5 ≤ o) (hL : o + 9 ≤ L.length) (hc : L[o - 1]'(by omega) = 0x3A#8) (hie : g.ie = ieW d1) (hd : L[o]'(by omega) = d1) (hn3 : 3 ≤ n) (hn9 : n ≤ 9)
    (hoff : g.off = BitVec.ofInt 32 ((n : Int) - 8)) (hw : win L (o + n - 8) = r13) (hdig : d1 ≠ 255#8) : ∃ m, 3 ≤ m ∧ m ≤ 9 ∧ LiveN m N r13 g := by
  cases h with
  | none h12 h13 h1 h2 h3 => exact absurd (ieW_inj (hie.symm.trans h2)) hdig
  | live m e1 e2 h3 h9 h1 h2 h4 h5 h6 h7 h8 h9' =>
    have hmn : m = n := by
      have h := h1.symm.trans hoff
      have : ∀ a b : Fin 10, 3 ≤ a.1 → 3 ≤ b.1 → BitVec.ofInt 32 ((a.1 : Int) - 8) = BitVec.ofInt 32 ((b.1 : Int) - 8) → a = b := by decide
      exact congrArg Fin.val (this ⟨m, by omega⟩ ⟨n, by omega⟩ h3 hn3 h)
    subst hmn
    have e : e1 = d1 := ieW_inj (h2.symm.trans hie)
    subst e
    have hh := h5.hit h3 h9 ho hL hc hw (fun hn => by rw [hd]; exact h6 hn)
    exact ⟨m, h3, h9, e1, e2, h1, h2, h4, hdig, fun _ => hh.2.2.2.1, h5, h6⟩

/-- A hit of the two compares: the due id with its digits, and the longer prefix. -/
theorem AIe.hit {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)} {t : MachineData}
    {j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {P : List UInt8} {a f : Nat} {s : MachineData} (h : AIe LG room dc x t j p q g P a f s)
    {n : Nat} {d1 : BitVec 8} (hn3 : 3 ≤ n) (hn9 : n ≤ 9) (hoff : g.off = BitVec.ofInt 32 ((n : Int) - 8)) (hie : g.ie = ieW d1)
    (hsound : ∀ (L : List (BitVec 8)) (o : Nat) (_ : 5 ≤ o) (hL : o + 9 ≤ L.length),
        L[o - 1]'(by omega) = 0x3A#8 → L[o]'(by omega) = d1 →
          (win L (o + n - 8) = s.regs.r13.toBitVec → ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN (L.drop o) n p.exprs.size) ∧
          (win L (o + n - 8) = s.regs.r12.toBitVec → 1 ≤ p.exprs.size ∧ ConLecheX86.Hand.Prove.F1.PsLinesPredict.HitN (L.drop o) n (p.exprs.size - 1)))
    (h1 : win x.L (off x.ls j + P.length) = s.regs.rbp.toBitVec) (h2 : win x.L (off x.ls j + P.length + (n - 1)) = s.regs.r13.toBitVec) :
    AHit LG room dc x t j p q g P a f n s ∧ ∃ m, 3 ≤ m ∧ m ≤ 9 ∧ LiveN m p.exprs.size s.regs.r13.toBitVec g := by
  have hF := h.1
  have hbp := hF.regs.1.2.2.2.2.2.2.1
  have hrm := hF.inb (c := 64) (by omega)
  obtain ⟨hw7, hd1⟩ := kIe_of8 (L := x.L) (o := off x.ls j + P.length) (by omega) (h1.trans (hbp.trans hie))
  have hcol : x.L[off x.ls j + P.length + 7 - 1]'(by omega) = 0x3A#8 := win_byte (i := 6) hw7 (by decide) (by omega)
  have hN := ((hsound x.L (off x.ls j + P.length + 7) (by omega) (by omega) hcol hd1).1 (by
    rw [show off x.ls j + P.length + 7 + n - 8 = off x.ls j + P.length + (n - 1) by omega]; exact h2)).numAtPlain
  have hF1 := hF.app hw7 (by decide)
  have ho : off x.ls j + (P ++ kIe).length = off x.ls j + P.length + 7 := by rw [List.length_append]; rfl
  obtain ⟨sI, hl, hI, hF2⟩ := hF1.num (n := n) (v := p.exprs.size) (by rw [ho]; exact hN) (by omega)
  refine ⟨⟨h, hn3, hn9, hoff, sI, hl, hI, hF2.win⟩, PredSt.live_of hF.regs.2.2.2 (o := off x.ls j + P.length + 7) (by omega) (by omega) hcol hie hd1 hn3 hn9 hoff
    (by rw [show off x.ls j + P.length + 7 + n - 8 = off x.ls j + P.length + (n - 1) by omega]; exact h2) ?_⟩
  have hD := hN.isD0 (by simp only [List.length_drop]; omega)
  simp only [List.getElem_drop, Nat.add_zero, hd1] at hD
  intro e; rw [e] at hD; exact absurd hD.2 (by decide)

/-- The loop's memory without the store. -/
def LoopFr (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (vi : V.Img) (ids : IdImg) (wi : W.Img) (g : Rd)
    (r : BitVec 64) : SepProp :=
  ((r + 72#64) ↦₆₄ ra.toBitVec) ∗ ((r + 64#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
  ((r + 56#64) ↦₆₄ t.regs.rbp.toBitVec) ∗ ((r + 48#64) ↦₆₄ t.regs.r12.toBitVec) ∗
  ((r + 40#64) ↦₆₄ t.regs.r13.toBitVec) ∗ (r ↦₆₄ g.fn) ∗ ((r + 8#64) ↦₆₄ g.ie) ∗ ((r + 16#64) ↦₃₂ g.off) ∗
  ((r + 20#64) ↦₃₂ g.w20) ∗ ((r + 24#64) ↦₆₄ g.cnt) ∗
  ((r + 32#64) ↦₆₄ (x.base + BitVec.ofNat 64 (ConLecheX86.Prove.F1.Lines.enc x.ls).length)) ∗
  memRegion (r - 8#64) 8 ∗ memRegion (r - 8#64 - BitVec.ofNat 64 dc) dc ∗
  (x.base ↦ᵣ x.L) ∗ (PfNat.nilAddr ↦ᵣ nilBytes) ∗ W.ro ∗ V.cells t.regs.r14.toBitVec vi ∗ IdCells t.regs.r14.toBitVec ids ∗
  W.cells t.regs.r14.toBitVec wi ∗ RdCells t.regs.r14.toBitVec g ∗ R

theorem loopMem_store (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (q : PImg V (withTab W))
    (g : Rd) (r : BitVec 64) : LoopMem dc x R ra t q g r =
      (StoreCells2 t.regs.r15.toBitVec t.regs.r14.toBitVec q.img ∗ LoopFr dc x R ra t q.vi q.ids q.wi g r) := by
  unfold LoopMem LoopFr PCells
  show _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ ((_ ∗ _ ∗ _ ∗ ((StoreCells2 _ _ q.img ∗ (V.cells _ q.vi ∗ IdCells _ q.ids)) ∗ W.cells _ q.wi) ∗ _) ∗ _) = _
  ac_rfl

omit [XHost] in
theorem max_eax {F A : BitVec 32} :
    (BitVec.setWidth 64 (if F.ult A = true then A else F) + 3#64).toNat = max F.toNat A.toNat + 3 := by
  have h1 := F.isLt
  have h2 := A.isLt
  rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  split
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq] at h; omega
  · rename_i h; simp only [BitVec.ult, decide_eq_true_eq] at h; omega

omit [XHost] in
theorem win_drop2 {Z : List UInt8} {o : Nat} {c1 c2 : List UInt8} (h : Win Z o (c1 ++ c2)) : Win Z (o + c1.length) c2 := by
  unfold Win at h ⊢
  have h' := congrArg (List.drop c1.length) h
  rw [List.drop_take, List.drop_drop, List.length_append, Nat.add_sub_cancel_left, List.drop_left' rfl] at h'
  exact h'

/-- The state at other registers, the lists' table freed of its premise. -/
theorem LoopCore.toRoom {LG' : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s s' : MachineData} {C : Prop} {p' : PState}
    (h : LoopCore (fun _ t v n => C → LG' p' t v n) room dc x t k p q g s) (hc : C)
    (hrsp : s'.regs.rsp = s.regs.rsp) (h14 : s'.regs.r14 = s.regs.r14) (h15 : s'.regs.r15 = s.regs.r15) (hdf : s'.df = s.df) (hk : Kept s s')
    (hbp : s'.regs.rbp = s.regs.rbp) : LoopCore (fun _ => LG' p') room dc x t k p q g s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := h
  exact ⟨by rw [hrsp]; exact a1, by rw [hrsp]; exact a2, h14.trans a3, h15.trans a4, hdf.trans a5, Kept.trans' a6 hk, by rw [hbp]; exact a7,
    a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    ⟨a20.name, a20.pnam, a20.num, a20.nam, a20.lst.mono (fun _ _ _ hg => hg hc), a20.lim, a20.bare⟩⟩

/-- The state with another counter. -/
theorem LoopCore.setCnt {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {k : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData}
    (h : LoopCore LG room dc x t k p q g s) (c : BitVec 64) : LoopCore LG room dc x t k p q { g with cnt := c } s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, ⟨a20.name, a20.pnam, a20.num, a20.nam, a20.lst, a20.lim, a20.bare⟩⟩

set_option maxHeartbeats 4000000 in
theorem ai_ie {k : Nat} (hk : XInfixAt code k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) {T : MachineState → Prop} (hold : OldH LG room dc x R ra t j p q T) (hrun : RunMadeH LG room dc x R ra t j p q T)
    (hV : TablesKeep2 V) (hLG : LGKeep LG) (g : Rd) (P : List UInt8) (a f : Nat) :
    (aicuts LG room dc x R ra t j p q).Region (fun st => Runs st.pc st.data T) (.ie g P a f) := by
  xenter hk
  have hI0 : AIe LG room dc x t j p q g P a f s := hpre
  obtain ⟨hF, hT, hv1, hv3, hsi, hdi, hdx⟩ := hpre
  obtain ⟨n, d1, d2, hn3, hn9, hoff, hie, hfn, hsound⟩ := hF.regs.2.2.2.sound
  have hrm := hF.inb (c := 64) (by omega)
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W64 (win x.L (off x.ls j + P.length)) :=
    hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec 0 .W64 (by decide) hdx
  have k0 := hF.rdok 0 8 (by decide) hdx
  obtain ⟨hS, hS7⟩ := AHit_adr hF hn3 hn9 hoff hdx
  have r1 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec (n - 1) .W64 (by simp only [Width.bytes]; omega) hS7
  have k1 := hF.rdok (n - 1) 8 (by omega) hS7
  have hS15 := hS 15 (by omega)
  have r2 := hF.rd (R := R) (ra := ra) (g' := g) s.regs.rsp.toBitVec (n + 15 - 8) .W64 (by simp only [Width.bytes]; omega) hS15
  have k2 := hF.rdok (n + 15 - 8) 8 (by omega) hS15
  obtain ⟨hsp, -, h14, h15, -, -, -, -, -, hok, hacc, -, -, -, -, -, -, hstk, -, -⟩ := hF.regs.1
  have ⟨hsr, hsw⟩ := hstk
  rw [hsp] at hsr hsw
  have hit' : win x.L (off x.ls j + P.length) = s.regs.rbp.toBitVec → win x.L (off x.ls j + P.length + (n - 1)) = s.regs.r13.toBitVec →
      ∀ s' : MachineData, Ln LG room dc x t j p q g P s' → s'.regs.rsi = s.regs.rsi → s'.regs.rdi = s.regs.rdi → s'.regs.rdx = s.regs.rdx →
      AHit LG room dc x t j p q g P a f n s' := by
    intro h1 h2 s' hF' e1 e2 e3
    obtain ⟨⟨_, b1, b2, b3, b4⟩, -⟩ := hI0.hit hn3 hn9 hoff hie hsound h1 h2
    exact ⟨⟨hF', hT, hv1, hv3, by rw [e1]; exact hsi, by rw [e2]; exact hdi, by rw [e3]; exact hdx⟩, b1, b2, b3, b4⟩
  xstep 5
  · xcut (.ieread g P a f)
    · exact ⟨hF.same, hT, hv1, hv3, hsi, hdi, hdx⟩
    · exact hm
  xstep 4
  · xcut (.ieread g P a f)
    · exact ⟨hF.same, hT, hv1, hv3, hsi, hdi, hdx⟩
    · exact hm
  ·
    xcut (.fin g P a f n)
    · exact hit' (by assumption) (by assumption) _ hF.same rfl rfl rfl
    · exact hm
  have h3 : wordOfBytes Width.W64 (List.take 8 (List.drop (off x.ls j + P.length + (n + 15 - 8)) x.L)) = 2481606957173770877#64 := by assumption
  clear r0 r1 r2
  have hcn := hF.cnt
  simp only [LoopMem]
  xstep 2
  ·
    xcut (.cnt g (g.cnt - 1#64) P a f n)
    · exact hit' (by assumption) (by assumption) _ hF.same rfl rfl rfl
    · simp only [LoopMem, rdCells_loc]; xsep hm
  have hc : g.cnt.slt 1#64 = false := by assumption
  have hlive := (hI0.hit hn3 hn9 hoff hie hsound (by assumption) (by assumption)).2
  have hc1 : 1 ≤ g.cnt.toInt := by
    have h := hc
    simp only [BitVec.slt, decide_eq_false_iff_not, show (1#64 : BitVec 64).toInt = 1 by decide] at h; omega
  obtain ⟨_, _, _, _, sI, hl, hI, hwI⟩ := hit' (by assumption) (by assumption) s hF rfl rfl rfl
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hLA := hF.lines
  have hPI : off x.ls j + (P ++ kIe ++ sI).length = off x.ls j + P.length + (n + 15 - 8) := by
    rw [List.length_append, List.length_append, hl, show kIe.length = 7 from rfl]; omega
  have hw8 : Win (bytesU x.L) (off x.ls j + (P ++ kIe ++ sI).length) ((kEnd1 ++ [10]) ++ kApp6) := by
    rw [hPI]; exact win_cmp (w := .W64) (n := 8) (by omega) rfl rfl h3 (by decide)
  have hwE : Win (bytesU x.L) (off x.ls j) ((P ++ kIe ++ sI ++ kEnd1) ++ [10]) := by
    rw [List.append_assoc (P ++ kIe ++ sI)]
    have := win_app' hwI hw8 rfl
    rw [← List.append_assoc] at this
    unfold Win at this ⊢
    have h' := congrArg (List.take (P ++ kIe ++ sI ++ (kEnd1 ++ [10])).length) this
    rw [List.take_take, Nat.min_eq_left (by simp only [List.length_append]; omega), List.take_left' rfl] at h'
    exact h'
  obtain ⟨hst, hoffn, hl12, hl192, hl51⟩ := appStep (room := room) hLA hF.lt hT hF.nlf (by omega) (by omega) hI hwE
  have hL64 : (ConLecheX86.Prove.F1.Lines.enc x.ls).length < 2 ^ 64 := by have := hLA.2.2.1; have := hLA.2.2.2; omega
  have hlen1 := off_succ hF.lt
  have c1 := hcn.bytes (by omega)
  have c2 := hcn.arena (by omega)
  have c3 := hcn.slots (by omega)
  have c4 := hcn.ids (by omega)
  have hnext : j + 1 < x.ls.length := by
    rcases Nat.lt_or_ge (j + 1) x.ls.length with h | h
    · exact h
    · exfalso
      have e : j + 1 = x.ls.length := by have := hF.lt; omega
      have := ConLecheX86.Prove.F1.PsLines.off_full x.ls
      rw [← e] at this; omega
  have hwn : Win (bytesU x.L) (off x.ls (j + 1)) kApp6 := by
    have h := win_drop2 hw8
    have e : off x.ls j + (P ++ kIe ++ sI).length + (kEnd1 ++ [(10 : UInt8)]).length = off x.ls (j + 1) := by
      rw [hPI, hoffn, hl, show (kEnd1 ++ [(10 : UInt8)]).length = 2 from rfl]; omega
    rw [e] at h
    exact h
  have hcn1 : CntOK x.ls (j + 1) (q.img.top + 3) q.img.limit (q.img.tapp.limit - q.img.tapp.count - 1) (q.ids.ne + 1) q.ids.cap (g.cnt - 1#64) :=
    CntOK.sub 1 hcn hL64 hF.lt (by omega) (fun _ => ⟨by omega, rfl, by omega, by omega, Nat.le_refl _⟩)
  have hsa : StoreAcc2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img := by rw [h14, h15]; exact hacc.1
  have hSt := hsa.state
  have hbx17 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 17#64 = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) := by
    rw [show (17#64) = BitVec.ofNat 64 17 from rfl, hS 17 (by omega), hoffn, hl]
    congr 2; omega
  have hRF : ∀ s' : MachineData, LoopCore LG room dc x t j p q g s' → s'.regs.r13 = s.regs.r13 → s'.regs.r10 = s.regs.r10 →
      s'.regs.rsi = s.regs.rsi → s'.regs.rdi = s.regs.rdi → s'.regs.rbx.toBitVec = x.base + BitVec.ofNat 64 (off x.ls (j + 1)) →
      RunF LG room dc x t j p q { g with cnt := g.cnt - 1#64 } a f s' := by
    intro s' hC e1 e2 e3 e4 e5
    exact { core := hC.setCnt _, mid := by rw [e1]; exact hF.regs.2.2.2.mid, live := by rw [e1]; exact hlive, r10 := by rw [e2]; exact hF.r10, lt := hF.lt, step := fun _ => hst,
            next := hnext, win := hwn, a_lt := hv1, f_lt := hv3, rsi := by rw [e3]; exact hsi, rdi := by rw [e4]; exact hdi, rbx := e5
            arena := by omega, slot := by omega, id := by omega, cnt := hcn1 }
  clear hS hS7 hS15 k1 k2 k0 hsound hit'
  refine X86WP.wpS_conseq (M' := Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img ∗
    LoopFr dc x R ra t q.vi q.ids q.wi { g with cnt := g.cnt - 1#64 } s.regs.rsp.toBitVec)) (fun m hm => by
      rw [h14, h15, ← loopMem_store]; simp only [LoopMem, rdCells_loc]; xsep hm) ?_
  generalize hFr : LoopFr dc x R ra t q.vi q.ids q.wi { g with cnt := g.cnt - 1#64 } s.regs.rsp.toBitVec = Fr
  have hF32 : BitVec.setWidth 32 s.regs.rdi.toBitVec = exAt q.ids f := by
    rw [hdi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hA32 : BitVec.setWidth 32 s.regs.rsi.toBitVec = exAt q.ids a := by
    rw [hsi]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega
  have hmem' : ∀ (r : BitVec 64) (m : DataMem), r = s.regs.rsp.toBitVec → Satisfies (StoreCells2 s.regs.r15.toBitVec s.regs.r14.toBitVec q.img ∗ Fr) m →
      Satisfies (LoopMem dc x R ra t q { g with cnt := g.cnt - 1#64 } r) m := by
    intro r m e hm
    subst e; subst hFr
    rw [loopMem_store, ← h14, ← h15]; exact hm
  have htop64 : q.img.top < 2 ^ 64 := by
    have h1 := hio.st.limit
    have h2 := hio.st.wf2.cap_le
    omega
  simp only [StoreCells2]
  xstep 7
  ·
    rename_i hne
    rw [hF32, hA32] at hne ⊢
    refine exit_end fun m hm => hold { g with cnt := g.cnt - 1#64 } a f _ (hRF _ (hF.regs.1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) rfl rfl rfl rfl hbx17)
      max_eax (fun h => ?_) (hmem' _ m rfl hm)
    rw [beq_eq_false_iff_ne] at hne
    apply hne
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    have h' : (BitVec.setWidth 64 (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) + 3#64).toNat = q.img.top := h
    rw [h', Nat.mod_eq_of_lt htop64]
  ·
    rename_i heq
    rw [hF32, hA32] at heq ⊢
    have hax : (BitVec.setWidth 64 (if (exAt q.ids f).ult (exAt q.ids a) = true then exAt q.ids a else exAt q.ids f) + 3#64).toNat = q.img.top := by
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htop64]
    have hef := hio.ex.cell f hv3
    have hea := hio.ex.cell a hv1
    have hcf : (exAt q.ids f).toNat = p.exprs[f] := hef
    have hca : (exAt q.ids a).toNat = p.exprs[a] := hea
    have hmx := max_eax (F := exAt q.ids f) (A := exAt q.ids a)
    rw [hax, hcf, hca] at hmx
    refine top_wpS (st := p.st) (img := q.img) (f := p.exprs[f]) (a := p.exprs[a]) (Fr := Fr) hio.st (hio.exDec _ (Array.getElem_mem hv3))
      (hio.exDec _ (Array.getElem_mem hv1)) ?_ ?_ hax hmx.symm (by omega) hsa ?_
    · show s.regs.rdi.toBitVec.toNat = _
      rw [hdi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids f).isLt; omega)]; exact hcf
    · show s.regs.rsi.toBitVec.toNat = _
      rw [hsi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (exAt q.ids a).isLt; omega)]; exact hca
    intro st' w s2 hmk hok' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 _ _
    obtain ⟨ef, hef⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem hv3))
    obtain ⟨ea, hea⟩ := Option.isSome_iff_exists.1 (hio.exDec _ (Array.getElem_mem hv1))
    obtain ⟨-, hX, hdec⟩ := ConLecheX86.Link.mkApp2_spec hio.st.wf hef hea hmk
    have hdec' : (st'.decodeE q.img.top).isSome := by rw [hdec]; rfl
    have hentry : p.exprs.size < q.ids.cap → exprEntryF2 p p.exprs.size (.app f a) =
        .ok { p with st := st', exprs := p.exprs.push q.img.top } := fun hc =>
      ConLecheX86.F2.Prove.F1.Apply.exprEntryF2_app rfl (by omega) hv3 hv1 hmk
    have hroomid : p.exprs.size < q.ids.cap := by omega
    have hM : MadeOK room x t.regs.r14.toBitVec j p q (.app f a) q.img.top
        { p with st := st', exprs := p.exprs.push q.img.top } ⟨newImg2 q.img p.exprs[f] p.exprs[a] w, q.vi, q.ids, q.wi⟩ :=
      { lt := hF.lt, step := fun _ => hst, entry := hentry, exprs := rfl, names := rfl, levels := rfl, img := hok'
        vok := hV.app hmk hio.st hok' (Grow2.new _ _ _ _) hok.2.1, vacc := hacc.2.1, dec := hdec', ids := rfl, wi := rfl, grow := Grow2.new _ _ _ _ }
    have hcore' := (hF.regs.1.setCnt (g.cnt - 1#64)).made (p' := { p with st := st', exprs := p.exprs.push q.img.top }) hLG
      (l := x.ls[j]'hF.lt) (fun hc => hst.trans (hentry hc))
    have hkp : Kept s s2 := by
      have h : Kept s { s2 with zmms := s.zmms } := ⟨rfl, rfl, rfl, rfl⟩
      rw [← e11] at h; exact h
    xrun hk stops ["ps_plain__run_made"]
    refine exit_end fun m hm => hrun { g with cnt := g.cnt - 1#64 } (.app f a) q.img.top _ ⟨newImg2 q.img p.exprs[f] p.exprs[a] w, q.vi, q.ids, q.wi⟩ _
      (hcore'.toRoom hroomid e3 e8 e9 e10 hkp e4) hM hroomid hnext hwn ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · show s2.regs.rbx.toBitVec = _
      rw [e2]; exact hbx17
    · show s2.regs.rax.toBitVec.toNat = _
      rw [e1]; exact hax
    · show s2.regs.r10.toBitVec = _
      rw [e5]; exact hF.r10
    · show MidSt p.exprs.size s2.regs.r13.toBitVec _ _ _
      rw [e7]; exact hF.regs.2.2.2.mid
    · show ∃ n, 3 ≤ n ∧ n ≤ 9 ∧ LiveN n p.exprs.size s2.regs.r13.toBitVec _
      rw [e7]; exact hlive
    · show CntOK _ _ (q.img.top + 3) q.img.limit (q.img.tapp.limit - q.img.tapp.count) _ _ _
      exact CntOK.mono hcn1 (Nat.le_refl _) (Nat.sub_le _ _)
    · rw [loopMem_store]
      show m ⊨ _ ∗ LoopFr dc x R ra t q.vi q.ids q.wi { g with cnt := g.cnt - 1#64 } s2.regs.rsp.toBitVec
      rw [e3, ← h14, ← h15]
      show m ⊨ _ ∗ LoopFr dc x R ra t q.vi q.ids q.wi { g with cnt := g.cnt - 1#64 } s.regs.rsp.toBitVec
      rw [hFr]; exact hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
