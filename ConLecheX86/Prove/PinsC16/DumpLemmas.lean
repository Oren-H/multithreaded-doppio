import ConLecheX86.Prove.PinsC16.Spec
import ConLecheX86.Prove.PinsC16.OpSpec
import ConLecheX86.Prove.Pins.Lines
import ConLecheX86.Prove.PinsC16.SArr
import ConLecheX86.Prove.Store.BvarView
import ConLecheX86.Prove.Store.AccGrow
import ConLecheX86.Prove.Pins.Spec
import ConLecheX86.Prove.Pins.OpSpec
import ConLecheX86.Prove.Pins.StrSpec
import ConLecheX86.Prove.Pins.Str
import ConLecheX86.Prove.F1.Line
import ConLecheX86.Prove.F1.ValBase
import Kraken.X64.Parser
import ConLecheX86Text.Pins1b

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Pins ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.PinsC16.Dump
open ConLecheX86.Prove.Pins

/-- `DeclLive` stands when the declaration words stay and the top grows. -/
theorem declLive_of_ext {st st' : Store} (hl : DeclLive st) (hd : st'.decl = st.decl) (ht : st.top ≤ st'.top) :
    DeclLive st' := by
  intro h hh
  have hh' : st.declOf h ≠ 0 := by
    unfold Store.declOf at hh ⊢
    rw [hd] at hh
    exact hh
  exact Nat.lt_of_lt_of_le (hl h hh') ht

theorem node_of_viewN {st : Store} {h : Handle} {w : NodeN} (hv : st.viewN? h = some w) :
    st.node? h = some (.n w) := by
  unfold Store.viewN? at hv
  split at hv
  · rename_i v hn
    cases hv
    exact hn
  · cases hv

theorem viewN_of_decodeN {st : Store} {h : Handle} (hd : (st.decodeN h).isSome = true) :
    ∃ w, st.viewN? h = some w := by
  cases hv : st.viewN? h with
  | none =>
    have h0 : st.decodeN h = none := by rw [Store.decodeN.eq_def, hv]
    rw [h0] at hd
    cases hd
  | some w => exact ⟨w, rfl⟩

/-- The format line. -/
abbrev fmtL : List UInt8 := lit "\"format\":\"con-leche-natop-pins/4\","

/-- No `"ops":[` line. -/
def NotOps (l : List UInt8) : Prop := (l == lit "\"ops\":[") = false

/-- The first bytes of an open line: no start of `"ops":[`. -/
def NQ (Q : List (BitVec 8)) : Prop := 3 ≤ Q.length ∧ F1.bytesU (Q.take 3) ≠ [34, 111, 112]

/-- Whole lines `ls` in the first `a` bytes of `B`, then the open line from `a` to the cursor `c`, no LF. -/
def Cur (B : List (BitVec 8)) (c a : Nat) (ls : Lines) : Prop :=
  a ≤ c ∧ c ≤ B.length ∧ LinesAt B a ls ∧ 0x0A#8 ∉ (B.drop a).take (c - a)

/-- At a line start `c` in the header: `{`, the format line, the header lines `hdr` (no `"ops":[`). -/
def LS (B : List (BitVec 8)) (c : Nat) (hdr : Lines) : Prop :=
  c ≤ B.length ∧ LinesAt B c (lit "\x7b" :: fmtL :: hdr) ∧ ∀ l ∈ hdr, NotOps l

/-- Inside a header line opened at `a` with the first bytes `Q`. -/
def HCur (B : List (BitVec 8)) (c a : Nat) (hdr : Lines) (Q : List (BitVec 8)) : Prop :=
  Cur B c a (lit "\x7b" :: fmtL :: hdr) ∧ (∀ l ∈ hdr, NotOps l) ∧ Q.length ≤ c - a ∧ (B.drop a).take Q.length = Q ∧
    NQ Q

theorem take_split {B X Y : List (BitVec 8)} {c m n : Nat} (h : (B.drop c).take (m + n) = X ++ Y)
    (hX : X.length = m) (hY : Y.length = n) : (B.drop c).take m = X ∧ (B.drop (c + m)).take n = Y := by
  rw [List.take_add, List.drop_drop] at h
  have hl := congrArg List.length h
  simp only [List.length_append, List.length_take, List.length_drop] at hl
  have e : ((B.drop c).take m).length = X.length := by
    simp only [List.length_take, List.length_drop]; omega
  exact List.append_inj h e

theorem byte_of_take1 {B : List (BitVec 8)} {k : Nat} {v : BitVec 8} (h : (B.drop k).take 1 = [v]) :
    ∃ hk : k < B.length, B[k] = v := by
  have hk : k < B.length := by
    have := congrArg List.length h
    simp only [List.length_take, List.length_drop, List.length_singleton] at this
    omega
  refine ⟨hk, ?_⟩
  rw [List.drop_eq_getElem_cons hk, List.take_succ_cons, List.take_zero] at h
  exact List.head_eq_of_cons_eq h

theorem len_of_take {B T : List (BitVec 8)} {c : Nat} (h : (B.drop c).take T.length = T) (hc : c ≤ B.length) :
    c + T.length ≤ B.length := by
  have := congrArg List.length h
  simp only [List.length_take, List.length_drop] at this
  omega

theorem cur_adv {B : List (BitVec 8)} {c a n : Nat} {ls : Lines} (h : Cur B c a ls)
    (hn : 0x0A#8 ∉ (B.drop c).take n) (hcn : c + n ≤ B.length) : Cur B (c + n) a ls := by
  obtain ⟨hac, -, hL, hno⟩ := h
  refine ⟨by omega, hcn, hL, ?_⟩
  have e : (B.drop a).take (c + n - a) = (B.drop a).take (c - a) ++ (B.drop c).take n := by
    rw [show c + n - a = (c - a) + n by omega, List.take_add, List.drop_drop, show a + (c - a) = c by omega]
  rw [e, List.mem_append]
  exact fun h' => h'.elim hno hn

theorem cur_lf {B : List (BitVec 8)} {c a : Nat} {ls : Lines} (h : Cur B c a ls) (hc : c < B.length)
    (hlf : B[c] = 0x0A#8) : Cur B (c + 1) (c + 1) (ls ++ [F1.bytesU ((B.drop a).take (c - a))]) := by
  obtain ⟨hac, -, hL, hno⟩ := h
  have hk : c - a < (B.drop a).length := by simp only [List.length_drop]; omega
  have hlf' : (B.drop a)[c - a] = 0x0A#8 := by
    rw [List.getElem_drop]
    simp only [show a + (c - a) = c by omega]
    exact hlf
  obtain ⟨h1, hline⟩ := linesAt_one hk hlf' hno
  have h2 := linesAt_append hL h1
  rw [hline, show a + (c - a + 1) = c + 1 by omega] at h2
  exact ⟨Nat.le_refl _, by omega, h2, by simp⟩

theorem cur_lit {B T : List (BitVec 8)} {c a : Nat} {ls : Lines} (h : Cur B c a ls)
    (hm : (B.drop c).take T.length = T) (hT : 0x0A#8 ∉ T) : Cur B (c + T.length) a ls :=
  cur_adv h (by rw [hm]; exact hT) (len_of_take hm h.2.1)

theorem cur_close {B P : List (BitVec 8)} {c a : Nat} {ls : Lines} (h : Cur B c a ls)
    (hm : (B.drop c).take (P.length + 1) = P ++ [0x0A#8]) (hP : 0x0A#8 ∉ P) :
    Cur B (c + P.length + 1) (c + P.length + 1) (ls ++ [F1.bytesU ((B.drop a).take (c + P.length - a))]) := by
  obtain ⟨h1, h2⟩ := take_split hm rfl rfl
  have h' := cur_lit h h1 hP
  obtain ⟨hk, hv⟩ := byte_of_take1 h2
  exact cur_lf h' hk hv

/-- A line at a line start: the literal `P` and its LF. -/
theorem ls_close {B P : List (BitVec 8)} {c : Nat} {ls : Lines} (h : LinesAt B c ls)
    (hm : (B.drop c).take (P.length + 1) = P ++ [0x0A#8]) (hP : 0x0A#8 ∉ P) :
    LinesAt B (c + P.length + 1) (ls ++ [F1.bytesU P]) := by
  have hc : c ≤ B.length := h.1
  have h0 : Cur B c c ls := ⟨Nat.le_refl _, hc, h, by simp⟩
  have h1 := (cur_close h0 hm hP).2.2.1
  rw [show c + P.length - c = P.length by omega, (take_split hm rfl rfl).1] at h1
  exact h1

/-- The first bytes of a line, from the bytes at its start. -/
theorem line_take {B Q : List (BitVec 8)} {a k j : Nat} (hq : (B.drop a).take Q.length = Q) (hj : j ≤ Q.length)
    (hk : j ≤ k) : (F1.bytesU ((B.drop a).take k)).take j = F1.bytesU (Q.take j) := by
  have e : ((B.drop a).take k).take j = Q.take j := by
    rw [List.take_take, ← hq, List.take_take, Nat.min_eq_left hk, Nat.min_eq_left hj]
  simp only [F1.bytesU, ← List.map_take, e]

theorem notOps_line {B Q : List (BitVec 8)} {a k : Nat} (hq : (B.drop a).take Q.length = Q) (hNQ : NQ Q)
    (hk : Q.length ≤ k) : NotOps (F1.bytesU ((B.drop a).take k)) := by
  unfold NotOps
  cases hb : (F1.bytesU ((B.drop a).take k) == lit "\"ops\":[")
  · rfl
  · exfalso
    have he := congrArg (List.take 3) (beq_iff_eq.mp hb)
    rw [line_take hq hNQ.1 (by have := hNQ.1; omega),
      show (lit "\"ops\":[").take 3 = [34, 111, 112] by decide +kernel] at he
    exact hNQ.2 he

theorem hcur_open {B Q : List (BitVec 8)} {c : Nat} {hdr : Lines} (h : LS B c hdr)
    (hm : (B.drop c).take Q.length = Q) (hQ : 0x0A#8 ∉ Q) (hNQ : NQ Q) : HCur B (c + Q.length) c hdr Q :=
  ⟨cur_lit ⟨Nat.le_refl _, h.1, h.2.1, by simp⟩ hm hQ, h.2.2, by omega, hm, hNQ⟩

theorem hcur_adv {B Q : List (BitVec 8)} {c a n : Nat} {hdr : Lines} (h : HCur B c a hdr Q)
    (hn : 0x0A#8 ∉ (B.drop c).take n) (hcn : c + n ≤ B.length) : HCur B (c + n) a hdr Q :=
  ⟨cur_adv h.1 hn hcn, h.2.1, by have := h.2.2.1; omega, h.2.2.2.1, h.2.2.2.2⟩

theorem hcur_lit {B Q T : List (BitVec 8)} {c a : Nat} {hdr : Lines} (h : HCur B c a hdr Q)
    (hm : (B.drop c).take T.length = T) (hT : 0x0A#8 ∉ T) : HCur B (c + T.length) a hdr Q :=
  hcur_adv h (by rw [hm]; exact hT) (len_of_take hm h.1.2.1)

/-- A literal `,` LF `P`: the header line closes, the next opens with `P`. -/
theorem hcur_field {B Q T P : List (BitVec 8)} {c a : Nat} {hdr : Lines} (hT : T = 44#8 :: 0x0A#8 :: P)
    (h : HCur B c a hdr Q) (hm : (B.drop c).take T.length = T) (hP : 0x0A#8 ∉ P) (hNP : NQ P) :
    HCur B (c + T.length) (c + 2) (hdr ++ [F1.bytesU ((B.drop a).take (c + 1 - a))]) P := by
  subst hT
  obtain ⟨h1, h2⟩ := take_split (B := B) (c := c) (m := 2) (n := P.length) (X := [44#8, 0x0A#8]) (Y := P)
    (by rw [show 2 + P.length = (44#8 :: 0x0A#8 :: P).length by simp; omega]; exact hm) rfl rfl
  have hc := cur_close (P := [44#8]) h.1 h1 (by decide)
  simp only [List.length_singleton] at hc
  have hc2 := cur_lit hc h2 hP
  have hnot := notOps_line h.2.2.2.1 h.2.2.2.2 (k := c + 1 - a) (by have := h.2.2.1; omega)
  refine ⟨?_, ?_, ?_, ?_, hNP⟩
  · rw [show c + (44#8 :: 0x0A#8 :: P).length = c + 1 + 1 + P.length by simp; omega]
    simpa using hc2
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact h.2.1 l hl
    · rw [List.mem_singleton.mp hl]; exact hnot
  · simp; omega
  · exact h2

/-- A literal `P` LF: the header line closes at a line start. -/
theorem hcur_close {B Q P : List (BitVec 8)} {c a : Nat} {hdr : Lines} (h : HCur B c a hdr Q)
    (hm : (B.drop c).take (P.length + 1) = P ++ [0x0A#8]) (hP : 0x0A#8 ∉ P) :
    LS B (c + P.length + 1) (hdr ++ [F1.bytesU ((B.drop a).take (c + P.length - a))]) := by
  have hc := cur_close h.1 hm hP
  have hnot := notOps_line h.2.2.2.1 h.2.2.2.2 (k := c + P.length - a) (by have := h.2.2.1; omega)
  refine ⟨hc.2.1, by simpa using hc.2.2.1, ?_⟩
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact h.2.1 l hl
  · rw [List.mem_singleton.mp hl]; exact hnot

/-! ### The header's toolchain -/

theorem strip_eq : ∀ {P l ys : List UInt8}, strip P l = some ys → l = P ++ ys
  | [], l, ys, h => by simp only [strip, Option.some.injEq] at h; simp [h]
  | _ :: _, [], _, h => by simp [strip] at h
  | p :: ps, x :: xs, ys, h => by
    simp only [strip] at h
    split at h
    · rename_i hpx
      rw [strip_eq h, beq_iff_eq.mp hpx]
      rfl
    · cases h

theorem strip_append : ∀ (P X : List UInt8), strip P (P ++ X) = some X
  | [], _ => rfl
  | p :: ps, X => by simp only [List.cons_append, strip, beq_self_eq_true, ite_true]; exact strip_append ps X

/-- A header line whose first two bytes are no `"t`: no toolchain line. -/
theorem tc_none {B Q : List (BitVec 8)} {a k : Nat} (hq : (B.drop a).take Q.length = Q) (h2 : 2 ≤ Q.length)
    (hk : Q.length ≤ k) (hne : F1.bytesU (Q.take 2) ≠ [34, 116]) :
    rdStrLine "\"toolchain\":" "," (F1.bytesU ((B.drop a).take k)) = none := by
  have hs : strip (lit "\"toolchain\":") (F1.bytesU ((B.drop a).take k)) = none := by
    cases hst : strip (lit "\"toolchain\":") (F1.bytesU ((B.drop a).take k)) with
    | none => rfl
    | some ys =>
      exfalso
      have he := congrArg (List.take 2) (strip_eq hst)
      rw [line_take hq h2 (by omega), List.take_append_of_le_length (by decide +kernel),
        show (lit "\"toolchain\":").take 2 = [34, 116] by decide +kernel] at he
      exact hne he
  simp only [rdStrLine, hs, Option.bind_eq_bind, Option.bind_none]

/-- **The toolchain line**: `"toolchain":` (from `a`), the string `pn_str` read (from `c`, `n` bytes), `,` LF. -/
theorem tc_line {B : List (BitVec 8)} {a c n : Nat} {str : String}
    (hq : (B.drop a).take 12 = (Tabs.dumpLits.drop 65).take 12) (hc : c = a + 12)
    (hno : 0x0A#8 ∉ (B.drop c).take n) (h44 : (B.drop (c + n)).take 2 = [44#8, 0x0A#8])
    (hrd : rdStr (F1.line (B.drop c)) = some (str, (F1.line (B.drop c)).drop n)) :
    rdStrLine "\"toolchain\":" "," (F1.bytesU ((B.drop a).take (c + n + 1 - a))) = some str := by
  obtain ⟨h44a, h44b⟩ := take_split (m := 1) (n := 1) (X := [44#8]) (Y := [0x0A#8]) h44 rfl rfl
  obtain ⟨hk1, hv1⟩ := byte_of_take1 h44a
  obtain ⟨hk2, hv2⟩ := byte_of_take1 h44b
  have hnB : n ≤ (B.drop c).length := by simp only [List.length_drop]; omega
  have hline : F1.line (B.drop c) = F1.bytesU ((B.drop c).take n) ++ [44] := by
    rw [F1.line_drop (L := B.drop c) (k := n) hnB (fun j hj hc' => hno (by
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp only [List.length_take]; omega, by simp only [List.getElem_take]; exact hc'⟩)),
      List.drop_drop, F1.line_of_ne hk1 (by rw [hv1]; decide), hv1, F1.line_of_lf hk2 hv2]
    rfl
  have hlen : (F1.bytesU ((B.drop c).take n)).length = n := by
    rw [F1.bytesU_length, List.length_take]; omega
  rw [hline, List.drop_left' hlen] at hrd
  have e : (B.drop a).take (c + n + 1 - a) = (Tabs.dumpLits.drop 65).take 12 ++ ((B.drop c).take n ++ [44#8]) := by
    rw [show c + n + 1 - a = 12 + (n + 1) by omega, List.take_add, hq, List.drop_drop, ← hc, List.take_add,
      List.drop_drop, h44a]
  rw [e, bytesU_append, bytesU_append,
    show F1.bytesU ((Tabs.dumpLits.drop 65).take 12) = lit "\"toolchain\":" by decide +kernel]
  simp only [rdStrLine, strip_append, Option.bind_eq_bind, Option.bind_some]
  rw [show F1.bytesU [44#8] = [44] by rfl, hrd]
  simp only [Option.bind_some]
  rw [show (([44] : List UInt8) == lit ",") = true by decide +kernel]
  rfl

theorem hdrTc_append : ∀ (t : Option String) (hdr ls : Lines), hdrTc t (hdr ++ ls) = hdrTc (hdrTc t hdr) ls
  | _, [], _ => rfl
  | _, _ :: hdr, ls => hdrTc_append _ hdr ls

theorem hdrTc_keep {hdr : Lines} {tc : String} (h : hdrTc none hdr = some tc) (ls : Lines) :
    hdrTc none (hdr ++ ls) = some tc := by
  rw [hdrTc_append, h, hdrTc_some]

/-! ### The reader's bytes -/

/-! ### UTF-8 bytes -/

theorem toUTF8_length (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  rw [F1.PsStr.toList_eq, Array.length_toList, String.toUTF8_eq_toByteArray, ← String.size_toByteArray]
  rfl

theorem utf8Bytes_eq (s : String) : utf8Bytes s = s.toUTF8.toList := by
  rw [utf8Bytes, F1.PsStr.toList_eq, String.toUTF8_eq_toByteArray]

theorem bytesU_map (L : List (BitVec 8)) : (F1.bytesU L).map UInt8.toBitVec = L := by
  simp [F1.bytesU, Function.comp_def]

/-! ## 3. The record and M6's `setH` -/

theorem mapM_snoc {α β : Type} {f : α → SB β} {os : List α} {o : α} {hs : List β} {b : β} {st st1 st2 : Store}
    (h1 : os.mapM f st = some (hs, st1)) (h2 : f o st1 = some (b, st2)) :
    (os ++ [o]).mapM f st = some (hs ++ [b], st2) := by
  rw [List.mapM_append]
  simp only [List.mapM_cons, List.mapM_nil, bind, StateT.bind, Option.bind_eq_bind, h1, Option.bind_some, h2]
  rfl

/-- The fields in `opOrder`, from the op objects in the file's order `opNameAt`. -/
def selOf (hs : List OpH) : List OpH :=
  [hs.getD 1 default, hs.getD 0 default, hs.getD 2 default, hs.getD 5 default, hs.getD 6 default,
    hs.getD 7 default, hs.getD 3 default, hs.getD 4 default, hs.getD 8 default, hs.getD 9 default, hs.getD 10 default]

theorem sel_eq {hs : List OpH} (hl : hs.length = 11) (hop : ∀ i, i < 11 → (hs.getD i default).op = opNameAt.getD i "") :
    opOrder.mapM (fun n => hs.find? (·.op == n)) = some (selOf hs) := by
  match hs, hl with
  | [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10], _ =>
    have e0 := hop 0 (by decide)
    have e1 := hop 1 (by decide)
    have e2 := hop 2 (by decide)
    have e3 := hop 3 (by decide)
    have e4 := hop 4 (by decide)
    have e5 := hop 5 (by decide)
    have e6 := hop 6 (by decide)
    have e7 := hop 7 (by decide)
    have e8 := hop 8 (by decide)
    have e9 := hop 9 (by decide)
    have e10 := hop 10 (by decide)
    simp only [List.getD_cons_zero, List.getD_cons_succ, opNameAt] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    simp [opOrder, selOf, List.find?, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]

/-- The field `f`'s op object: `j` with `fieldAt[j] = f`. -/
theorem sel_field (hs : List OpH) : ∀ f, f < 11 → ∃ j, j < 11 ∧ fieldAt.getD j 0 = f ∧
    (selOf hs).getD f default = hs.getD j default := by
  intro f hf
  match f, hf with
  | 0, _ => exact ⟨1, by decide, rfl, rfl⟩
  | 1, _ => exact ⟨0, by decide, rfl, rfl⟩
  | 2, _ => exact ⟨2, by decide, rfl, rfl⟩
  | 3, _ => exact ⟨5, by decide, rfl, rfl⟩
  | 4, _ => exact ⟨6, by decide, rfl, rfl⟩
  | 5, _ => exact ⟨7, by decide, rfl, rfl⟩
  | 6, _ => exact ⟨3, by decide, rfl, rfl⟩
  | 7, _ => exact ⟨4, by decide, rfl, rfl⟩
  | 8, _ => exact ⟨8, by decide, rfl, rfl⟩
  | 9, _ => exact ⟨9, by decide, rfl, rfl⟩
  | 10, _ => exact ⟨10, by decide, rfl, rfl⟩

/-- **The record holds `setH`'s variant**: word 0 the toolchain, op block `fieldAt[j]` op object `j`. -/
theorem recOK_of {rws : List (BitVec 64)} {hT : Handle} {hs : List OpH} (hl : hs.length = 11)
    (h0 : rws.getD 0 0 = BitVec.ofNat 64 hT)
    (hb : ∀ i, i < 11 → OpBlockOK rws (opBlock (fieldAt.getD i 0)) (hs.getD i default).pin
      (hs.getD i default).proofs (hs.getD i default).typePins) :
    RecOK rws 0 ⟨hT, (selOf hs).map (·.pin), (selOf hs).map (·.proofs), (selOf hs).map (·.typePins)⟩ := by
  refine ⟨h0, rfl, rfl, rfl, ?_⟩
  intro f hf
  obtain ⟨j, hj, hfj, hsel⟩ := sel_field hs f hf
  have hlen : (selOf hs).length = 11 := rfl
  have e1 : ((selOf hs).map (·.pin)).getD f 0 = ((selOf hs).getD f default).pin := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hf)]
    rfl
  have e2 : ((selOf hs).map (·.proofs)).getD f [] = ((selOf hs).getD f default).proofs := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hf)]
    rfl
  have e3 : ((selOf hs).map (·.typePins)).getD f [] = ((selOf hs).getD f default).typePins := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hf)]
    rfl
  rw [e1, e2, e3, hsel, show 0 + 16 + 16 * f = opBlock (fieldAt.getD j 0) by rw [hfj, opBlock]; try omega]
  exact hb j hj

/-- An op block is read only in its 16 words. -/
theorem opBlockOK_congr {ws ws' : List (BitVec 64)} {b : Nat} {pin : Handle} {prf : List Handle}
    {tps : List (Handle × Handle)} (h : OpBlockOK ws b pin prf tps)
    (he : ∀ q, b ≤ q → q < b + 16 → ws'.getD q 0 = ws.getD q 0) : OpBlockOK ws' b pin prf tps := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by rw [he b (by omega) (by omega)]; exact h0, by rw [he (b + 1) (by omega) (by omega)]; exact h1,
    by rw [he (b + 2) (by omega) (by omega)]; exact h2, h3, h4, ?_, ?_⟩
  · intro i hi
    rw [he (b + 4 + i) (by omega) (by omega)]
    exact h5 i hi
  · intro i hi
    rw [he (b + 12 + i) (by omega) (by omega)]
    exact h6 i hi

/-- Two op objects' fields are two blocks. -/
theorem field_ne : ∀ i, i < 11 → ∀ j, j < 11 → i ≠ j → fieldAt.getD i 0 ≠ fieldAt.getD j 0 := by decide

variable [XHost]

end ConLecheX86.Prove.PinsC16.Dump
