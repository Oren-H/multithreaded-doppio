import ConLecheX86.Plain.F2.Prove.F1.PsLines3Fn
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
open ConLecheX86.Prove.F1.PsLines (off Win)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec)

open ConLecheX86.Prove.F1.PsLines (off_succ off_lt in_bytes win_cmp win_head win_join lineInv_in win_prefix win_ovl_ie win_lend win_app'
  bytesU_take_length nlf_bytesU nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Swar
open _root_.ConLecheX86.Hand.Prove.F1.PsLinesPredict (digitsN digitsN_length lf_not_mem_digitsN intText_digitsN)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

omit [XHost] in
theorem win_take1 {Z : List UInt8} {o : Nat} {c1 c2 : List UInt8} (h : Win Z o (c1 ++ c2)) : Win Z o c1 := by
  unfold Win at h ⊢
  have h' := congrArg (List.take c1.length) h
  rw [List.take_take, Nat.min_eq_left (by rw [List.length_append]; lia), List.take_left' rfl] at h'
  exact h'

/-- **The due id stands behind the function**: the two compares. -/
theorem LpStW.due_hit {kw : List UInt8} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (h3 : 3 ≤ n) (h9 : n ≤ 9) {o : Nat} (hrm : o + 64 ≤ x.L.length) (h1 : ConLecheX86.F2.Prove.F1.PsLines2.win x.L o = g.ie)
    (h2 : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (o + (n - 1)) = s.regs.r13.toBitVec) :
    Win (bytesU x.L) o kIe ∧ NumAt (x.L.drop (o + 7)) n p.exprs.size := by
  obtain ⟨d1, d2, -, hie, -, -, -, hdue, hd9⟩ := h.due
  obtain ⟨hw7, hd1⟩ := kIe_of8 (L := x.L) (o := o) (by lia) (h1.trans hie)
  have hcol : x.L[o + 7 - 1]'(by lia) = 0x3A#8 := win_byte (i := 6) hw7 (by decide) (by lia)
  exact ⟨hw7, (hdue.hit h3 h9 (o := o + 7) (by lia) (by lia) hcol (by rw [show o + 7 + n - 8 = o + (n - 1) by lia]; exact h2)
    (fun hn => by rw [hd1]; exact hd9 hn)).numAtPlain⟩

/-- **The whole line, and the next one begins with `{"app":{"arg":`.** -/
theorem LpStW.line {kw : List UInt8} {LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop} {room : Room} {dc : Nat} {x : LsArgs V (withTab W)}
    {t : MachineData} {n j : Nat} {p : PState} {q : PImg V (withTab W)} {g : Rd} {s : MachineData} (h : LpStW kw LG room dc x t n j p q g s)
    (h9 : n ≤ 9) {P : List UInt8} {a f : Nat} (hF : FnOK P a f) (hW : Win (bytesU x.L) (off x.ls j) P) (ha : a < p.exprs.size) (hf : f < p.exprs.size)
    (hrm : off x.ls j + P.length + 64 ≤ x.L.length) (hw7 : Win (bytesU x.L) (off x.ls j + P.length) kIe)
    (hN : NumAt (x.L.drop (off x.ls j + P.length + 7)) n p.exprs.size)
    (h3 : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (off x.ls j + P.length + 7 + n) = 2481606957173770877#64)
    (h4 : ConLecheX86.F2.Prove.F1.PsLines2.win x.L (off x.ls j + P.length + 7 + n + 8) = 4189024344361564986#64) :
    (∀ hj : j < x.ls.length, lineStep room p x.ls[j] = exprEntryF2 p p.exprs.size (.app f a)) ∧
      (∃ hj : j < x.ls.length, 12 ≤ (x.ls[j]'(hj)).length + 1 ∧ (x.ls[j]'(hj)).length + 1 ≤ 128) ∧
      (j + 1 < x.ls.length ∧ Win (bytesU x.L) (off x.ls (j + 1)) kApp0) ∧ off x.ls (j + 1) = off x.ls j + P.length + n + 9 := by
  have hLA : LinesAt x.ls x.L := h.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hok := h.core.2.2.2.2.2.2.2.2.2.1
  have hio := hok.1
  have hsz := hio.ex.size
  have hle := hio.ex.le
  have hcap := hio.cap
  have hDl : n ≤ (x.L.drop (off x.ls j + P.length + 7)).length := by rw [List.length_drop]; lia
  have hI := hN.text hDl (by lia)
  have hl := bytesU_take_length hDl
  generalize hsI : bytesU ((x.L.drop (off x.ls j + P.length + 7)).take n) = sI at hI hl
  have hwI : Win (bytesU x.L) (off x.ls j) (P ++ kIe ++ sI) := by
    rw [← hsI]
    exact win_app' (win_app' hW hw7 rfl) (win_lend hDl) (by rw [List.length_append]; rfl)
  have hP : (P ++ kIe ++ sI).length = P.length + 7 + n := by rw [List.length_append, List.length_append, hl]; rfl
  have w16 : Win (bytesU x.L) (off x.ls j + P.length + 7 + n) ((kEnd1 ++ [10]) ++ kApp0) :=
    win_app' (c := [0x7D, 0x0A, 0x7B, 0x22, 0x61, 0x70, 0x70, 0x22]) (d := [0x3A, 0x7B, 0x22, 0x61, 0x72, 0x67, 0x22, 0x3A])
      (win_cmp (w := .W64) (n := 8) (by lia) rfl rfl h3 (by decide)) (win_cmp (w := .W64) (n := 8) (by lia) rfl rfl h4 (by decide)) rfl
  have hwE : Win (bytesU x.L) (off x.ls j) ((P ++ kIe ++ sI ++ kEnd1) ++ [10]) := by
    rw [List.append_assoc (P ++ kIe ++ sI)]
    exact win_app' hwI (win_take1 w16) (by rw [hP]; lia)
  obtain ⟨hst, hoffn, hl12, -, hl51⟩ := appStep (room := room) hLA h.lt hF hF.nlf (by lia) (by lia) hI hwE
  have hlen1 := off_succ h.lt
  have hc1 : 1 ≤ (lpCnt g p.exprs.size).toInt := by rw [lpCnt_toInt h.low.1 h.low.2]; have := h.low.1; lia
  have c1 := h.cnt.bytes (by lia)
  refine ⟨fun _ => hst, ⟨h.lt, hl12, by lia⟩, ⟨?_, ?_⟩, by rw [hoffn, hl]; lia⟩
  · rcases Nat.lt_or_ge (j + 1) x.ls.length with h' | h'
    · exact h'
    · exfalso
      have e : j + 1 = x.ls.length := by have := h.lt; lia
      have := ConLecheX86.Prove.F1.PsLines.off_full x.ls
      rw [← e] at this; lia
  · have h' := win_drop2 w16
    rw [show off x.ls j + P.length + 7 + n + (kEnd1 ++ [(10 : UInt8)]).length = off x.ls (j + 1) by
      rw [hoffn, hl, show (kEnd1 ++ [(10 : UInt8)]).length = 2 from rfl]] at h'
    exact h'

/-- The places behind the function: `rdx` stands `n + 6` before its end. -/
theorem ie_adr {x : LsArgs V (withTab W)} {j a n c : Nat} {r r10 : BitVec 64} (h : r + BitVec.ofNat 64 (n + 6) = lpAt x j a)
    (h10 : r10 = BitVec.ofNat 64 n - 8#64) (h9 : n ≤ 9) (hc : 22 ≤ n + c) : r + r10 * 2#64 + BitVec.ofNat 64 c = lpAt x j (a + (n + c - 22)) := by
  have e1 : ∀ n : Fin 10, (BitVec.ofNat 64 n.1 - 8#64) * 2#64 + BitVec.ofNat 64 (22 - n.1) = BitVec.ofNat 64 (n.1 + 6) := by decide
  have e2 : BitVec.ofNat 64 c = BitVec.ofNat 64 (22 - n) + BitVec.ofNat 64 (n + c - 22) := by
    rw [BitVec.ofNat_add_ofNat]; congr 1; lia
  rw [e2, h10, ← BitVec.add_assoc, BitVec.add_assoc r, e1 ⟨n, by lia⟩, h]
  simp only [lpAt, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; rw [Nat.add_assoc]

/-- The first of them. -/
theorem ie_adr0 {x : LsArgs V (withTab W)} {j a n : Nat} {r r10 : BitVec 64} (h : r + BitVec.ofNat 64 (n + 6) = lpAt x j a)
    (h10 : r10 = BitVec.ofNat 64 n - 8#64) : r + r10 + 14#64 = lpAt x j a := by
  have e6 : BitVec.ofNat 64 (n + 6) = BitVec.ofNat 64 n + 6#64 := (BitVec.ofNat_add_ofNat n 6).symm
  have e : ∀ r N : BitVec 64, r + (N - 8#64) + 14#64 = r + (N + 6#64) := by intro r N; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [h10, e, ← e6, h]

omit [XHost] in
/-- A node lies below the arena's top. -/
theorem kid_below_top {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Nat} (hd : (st.decodeE h).isSome) : h + 3 ≤ img.top := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 := hok.wf2.span h ent hent
  have h2 := hok.top
  have h5 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · lia
    · have := two_le_words ent.node; lia
  simp only [Handle] at h1
  lia

/-- The id `a` stands for a node. -/
theorem id_dec {p : PState} {q : PImg V (withTab W)} (h : ImgOK p q.img q.ids) {a : Nat} (ha : a < p.exprs.size) :
    (p.st.decodeE (exAt q.ids a).toNat).isSome := by
  rw [show (exAt q.ids a).toNat = p.exprs[a]'ha from h.ex.cell a ha]
  exact h.exDec _ (Array.getElem_mem ha)

omit [XHost] in
/-- **A child that is the line before is the younger one**: its node is the arena's last. -/
theorem last_max {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {f a l r : Nat} (hf : (st.decodeE f).isSome) (ha : (st.decodeE a).isSome)
    (hr : l = r) (ht : r + 3 = img.top) (hone : a = l ∨ f = l) : max f a = r := by
  have h1 := kid_below_top hok hf
  have h2 := kid_below_top hok ha
  rcases hone with h | h <;> lia

/-- The `n` digits of the due id are a number text. -/
theorem digitsN_tx {n v : Nat} (h1 : 1 ≤ n) (h9 : n ≤ 9) (hlo : 10 ^ (n - 1) ≤ v) (hhi : v < 10 ^ n) : NumTx (digitsN n v) v := by
  have hl := digitsN_length n v
  have hb : bytesU (((digitsN n v).map UInt8.toBitVec).take n) = digitsN n v := by
    rw [List.take_of_length_le (by rw [List.length_map, hl]; exact Nat.le_refl _), bytesU, List.map_map]
    exact List.map_id _
  have h : NumAt ((digitsN n v).map UInt8.toBitVec) n v := ⟨h1, hb, hhi, Or.inr hlo⟩
  have h' := h.text (by rw [List.length_map, hl]; exact Nat.le_refl _) (by lia)
  rwa [hb] at h'

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
