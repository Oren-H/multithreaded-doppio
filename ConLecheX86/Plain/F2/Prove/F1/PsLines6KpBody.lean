import ConLecheX86.Plain.F2.Prove.F1.PsLines6KnOpen
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Txt
import ConLecheX86.Plain.F2.Prove.F1.PsLines6Kn
import ConLecheX86.Plain.F2.Prove.F1.PsLines3Read

open ConLecheX86 ConLecheX86.F2 ConLecheX86.F2.Prove ConLecheX86.F2.Prove.F1 ConLecheX86.F2.Prove.F1.PsLines2

namespace ConLecheX86.Plain

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.Lines (lineStep linesM)
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsLines (off Win win_app' win_cmp win_lend win_prefix in_bytes rd_at_off bytesU_take_length)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec BinderInfoRec)

namespace ConLecheX86.F2.Prove.F1.PsLines2
open ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

/-- The window that ends where a number of `n` digits at byte `a` would. -/
theorem lpAt_back {x : LsArgs V (withTab W)} {j a n : Nat} {r r10 : BitVec 64} (h : r = lpAt x j a) (h10 : r10 = BitVec.ofNat 64 n - 8#64) (ha : 8 ≤ a) :
    r + r10 = lpAt x j (a + n - 8) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 8 := ⟨a - 8, by omega⟩
  have e : ∀ c y z : BitVec 64, c + (y + 8#64) + (z - 8#64) = c + (y + z) := by
    intro c y z; rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm 8#64, BitVec.sub_add_cancel]
  have e1 : BitVec.ofNat 64 (off x.ls j + (b + 8)) = BitVec.ofNat 64 (off x.ls j + b) + 8#64 := by
    rw [show off x.ls j + (b + 8) = off x.ls j + b + 8 by omega, BitVec.ofNat_add]
  have e2 : BitVec.ofNat 64 (off x.ls j + (b + 8 + n - 8)) = BitVec.ofNat 64 (off x.ls j + b) + BitVec.ofNat 64 n := by
    rw [show off x.ls j + (b + 8 + n - 8) = off x.ls j + b + n by omega, BitVec.ofNat_add]
  rw [h, h10]
  show x.base + BitVec.ofNat 64 _ + _ = x.base + BitVec.ofNat 64 _
  rw [e1, e2]; exact e _ _ _

theorem lpAt_sub8 {x : LsArgs V (withTab W)} {j a : Nat} {r : BitVec 64} (h : r = lpAt x j (a + 8)) : r - 8#64 = lpAt x j a := by
  have e1 : BitVec.ofNat 64 (off x.ls j + (a + 8)) = BitVec.ofNat 64 (off x.ls j + a) + 8#64 := by
    rw [show off x.ls j + (a + 8) = off x.ls j + a + 8 by omega, BitVec.ofNat_add]
  rw [h]
  show x.base + BitVec.ofNat 64 _ - _ = x.base + BitVec.ofNat 64 _
  rw [e1, ← BitVec.add_assoc]; exact BitVec.add_sub_cancel _ _

omit [XHost] in
theorem piWs_last (bi : BinderInfoRec) : piWs bi = (piWs bi).dropLast ++ [((biText bi).length + 21, 4189044075680375340#64)] := by
  cases bi <;> rfl

omit [XHost] in
theorem piFix_length (bi : BinderInfoRec) : (kPi0 ++ (biText bi ++ [0x22]) ++ kBody.drop 1).length = 6 + ((biText bi).length + 29) := by
  cases bi <;> rfl

omit [XHost] in
theorem piFix_nlf (bi : BinderInfoRec) : (10 : UInt8) ∉ kPi0 ++ (biText bi ++ [0x22]) ++ kBody.drop 1 := by
  cases bi <;> decide

omit [XHost] in
theorem biText_length (bi : BinderInfoRec) : (biText bi).length ≤ 14 := by cases bi <;> decide

set_option maxHeartbeats 4000000 in
/-- The last fixed word, the body's id, `,"name":`, the name's number in its table. -/
theorem kp_body {k : Nat} (hk : XInfixAt lcode k) (LG : PState → BitVec 64 → BitVec 32 → BitVec 32 → Prop)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (h6 : 6 ≤ n) (h8 : n ≤ 8)
    (hA : RdLoopAcc t.regs.r14.toBitVec) {T : MachineState → Prop} (j : Nat) (p : PState) (q : PImg V (withTab W)) (c0 t0 : Nat) (g : Rd) (bi : BinderInfoRec) :
    (Kpcuts LG room dc x R ra t n j p q c0 t0).Region (fun st => Runs st.pc st.data T) (.body g bi) := by
  xenter hk
  dsimp only [KpCut.g]
  obtain ⟨h0, -, hws, hdx⟩ := hpre
  have h14 := h0.core.2.2.1
  have hLA := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrL := h0.core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK := hA.2.1
  have hM := hA.2.2.1
  have hN := hA.2.2.2
  rw [← h14] at hK hM hN
  have hbl := biText_length bi
  have hrm := in_bytes hLA h0.lt (win_prefix hLA h0.lt (by decide) h0.win) (show 64 ≤ 64 by omega)
  have h6l : kPiW.length = 6 := rfl
  have h10 := h0.r10n (by omega) (by omega)
  have rd := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : off x.ls j + a + 8 ≤ x.L.length) =>
    rd_at (Q := LoopMem dc x (LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n) ∗ (KtCells t.regs.r14.toBitVec ∗ R)) ra t (qSt q c0 t0) g
      s.regs.rsp.toBitVec) (off x.ls j + a) .W64 (by simp only [LoopMem]; xent) (by simp only [Width.bytes]; omega) ha
  have rk := fun (a : Nat) (addr : BitVec 64) (ha : addr = lpAt x j a) (hb : off x.ls j + a + 8 ≤ x.L.length) =>
    rd_at_off (n := 8) hrL (o := off x.ls j + a) (by omega) hLA.2.2.2 ha
  generalize hbL : (biText bi).length = bl at *
  have a1 : s.regs.rdx.toBitVec - 8#64 = lpAt x j (6 + (bl + 21)) := lpAt_sub8 (hdx.trans (lpAt_eq (by omega)))
  have r1 := rd _ _ a1 (by omega)
  have k1 := rk _ _ a1 (by omega)
  xstep 2
  clear r1 k1
  have w1 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425288 4189044075680375340#64
  have o1 := kt_ok hK 2425288
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e1
  clear w1 o1
  have hW0 : Win (bytesU x.L) (off x.ls j) (kPi0 ++ (biText bi ++ [0x22]) ++ kBody.drop 1) := by
    refine pi_fixed h0.win (by omega) fun w hw => ?_
    rw [piWs_last, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hws w hw
    · rw [hbL]; show win x.L (off x.ls j + 6 + (bl + 21)) = _; rw [Nat.add_assoc]; exact e1
  have hl0 := piFix_length bi
  rw [hbL] at hl0
  have hnl0 := piFix_nlf bi
  have hrm0 := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl0 hW0) (show 64 ≤ 64 by omega)
  have hBody8 : Win (bytesU x.L) (off x.ls j + (6 + (bl + 21))) (kBody.drop 1) := by
    have h := win_drop2 hW0
    have e : (kPi0 ++ (biText bi ++ [0x22])).length = 6 + (bl + 21) := by
      have h' := hl0; rw [List.length_append, show (kBody.drop 1).length = 8 from rfl] at h'; omega
    rwa [e] at h
  have hcol : x.L[off x.ls j + (6 + (bl + 29)) - 1]'(by omega) = 0x3A#8 := by
    have h : ∀ (i : Nat) (hi : i < x.L.length), i = off x.ls j + (6 + (bl + 21)) + 7 → x.L[i]'hi = 0x3A#8 := by
      rintro i hi rfl; exact win_byte (i := 7) hBody8 (by decide) hi
    exact h _ _ (by omega)
  clear hws e1 hBody8 a1
  have a2 := lpAt_back hdx h10 (by omega)
  have r2 := rd _ _ a2 (by omega)
  have k2 := rk _ _ a2 (by omega)
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e2
  clear r2 k2
  have hNB := h0.last_hit (by omega) h8 (o := off x.ls j + (6 + (bl + 29))) (by omega) (by omega) hcol (by
    rw [show off x.ls j + (6 + (bl + 29)) + n - 8 = off x.ls j + (6 + (bl + 29) + n - 8) by omega]; exact e2)
  clear hcol e2
  have hsB := hNB.text hNB.le (by omega)
  have hlB := bytesU_take_length hNB.le
  have hW1 := win_app' hW0 (win_lend hNB.le) (by rw [hl0])
  have hB1 : BodyOK HdPi (kPi0 ++ (biText bi ++ [0x22]) ++ kBody.drop 1 ++ bytesU ((x.L.drop (off x.ls j + (6 + (bl + 29)))).take n)) bi (p.exprs.size - 1) :=
    ⟨_, _, rfl, rfl, hsB⟩
  have hnl1 : (10 : UInt8) ∉ kPi0 ++ (biText bi ++ [0x22]) ++ kBody.drop 1 ++ bytesU ((x.L.drop (off x.ls j + (6 + (bl + 29)))).take n) := by
    rw [List.mem_append, not_or]; exact ⟨hnl0, hsB.1⟩
  have hl1 : (kPi0 ++ (biText bi ++ [0x22]) ++ kBody.drop 1 ++ bytesU ((x.L.drop (off x.ls j + (6 + (bl + 29)))).take n)).length = 6 + (bl + 29) + n := by
    rw [List.length_append, hl0, hlB]
  generalize kPi0 ++ (biText bi ++ [0x22]) ++ kBody.drop 1 ++ bytesU ((x.L.drop (off x.ls j + (6 + (bl + 29)))).take n) = P1 at hW1 hB1 hnl1 hl1
  have hrm1 := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl1 hW1) (show 64 ≤ 64 by omega)
  rw [hl1] at hrm1
  clear hNB hsB hlB hW0 hnl0 hrm0 hrm
  xstep 1
  rw [BitVec.add_comm] at a2
  generalize s.regs.r10.toBitVec + s.regs.rdx.toBitVec = d at a2 ⊢
  have a3 : d + 8#64 = lpAt x j (6 + (bl + 29) + n) := (lpAt_add a2).trans (lpAt_eq (by omega))
  have a4 : d + 16#64 = lpAt x j (6 + (bl + 29) + n + 8) := (lpAt_add a2).trans (lpAt_eq (by omega))
  have r3 := rd _ _ a3 (by omega)
  have k3 := rk _ _ a3 (by omega)
  xstep 1
  clear r3 k3
  have w3 := kt_rd (R := R) (dc := dc) (x := x) (ra := ra) (q := qSt q c0 t0) (g := g) (r := s.regs.rsp.toBitVec) (w := BitVec.ofInt 32 ((n : Int) - 8)) (v := tailW n)
    (congrArg _ h14) 2425296 4189022123868430892#64
  have o3 := kt_ok hK 2425296
  xstep 2
  · xcut (.slow g)
    · exact h0.same
    · exact hm
  rename_i e3
  clear w3 o3
  have hW2 : Win (bytesU x.L) (off x.ls j) (P1 ++ kName) :=
    win_app' hW1 (win_cmp (w := .W64) (n := 8) (o := off x.ls j + (6 + (bl + 29) + n)) (by omega) rfl rfl e3 (by decide)) (by rw [hl1])
  have hnl2 : (10 : UInt8) ∉ P1 ++ kName := by rw [List.mem_append, not_or]; exact ⟨hnl1, by decide⟩
  have hl2 : (P1 ++ kName).length = 6 + (bl + 29) + n + 8 := by rw [List.length_append, hl1]; rfl
  have hNm : KNm HdPi bi p (P1 ++ kName) := ⟨P1, hB1, rfl⟩
  have hrm2 := in_bytes hLA h0.lt (win_prefix hLA h0.lt hnl2 hW2) (show 64 ≤ 64 by omega)
  generalize P1 ++ kName = P at hW2 hnl2 hl2 hNm hrm2
  have a5 : d + 16#64 = lpAt x j P.length := a4.trans (lpAt_eq hl2.symm)
  clear e3 hW1 hB1 hnl1 hl1 hrm1 a3 a4 a2
  have r4 := rd _ _ a5 (by omega)
  have k4 := rk _ _ a5 (by omega)
  xstep 1
  clear r4 k4
  refine kn_open fun ks ns hT hz => ?_
  have m5 := kn_mul_rd (dc := dc) (x := x) (A := LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0)
    (g := g) (r := s.regs.rsp.toBitVec) (ks := ks) (ns := ns) (S := s.regs.r14.toBitVec) (congrArg _ h14)
  have o5 := RdOK.of_wr hM
  have hs := slot12 (win x.L (off x.ls j + P.length))
  have hslt := slot_lt (k := 12) (by decide) (win x.L (off x.ls j + P.length))
  xstep 3
  clear m5 o5
  change ((11400714819323198485#64 * win x.L (off x.ls j + P.length)) >>> 52).toNat = _ at hs
  generalize (11400714819323198485#64 * win x.L (off x.ls j + P.length)) >>> 52 = i at hs ⊢
  have hi : i.toNat < 4096 := by rw [hs]; exact hslt
  have hiv : i = BitVec.ofNat 64 (slot 12 (win x.L (off x.ls j + P.length))) := by rw [← hs, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have m6 := kn_key_rd (dc := dc) (x := x) (A := LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0)
    (g := g) (r := s.regs.rsp.toBitVec) (ks := ks) (ns := ns) (S := s.regs.r14.toBitVec) (idx := i) (congrArg _ h14) (by rw [hT.lk]; exact hi)
  have o6 := RdOK.of_wr (kn_key_ok hN hi)
  xstep 2
  · xcut (.nmiss g bi P)
    · exact ⟨h0.same, hNm, ⟨hW2, hnl2, a5⟩, rfl, hiv⟩
    · exact kn_close hT hz hm
  rename_i e6
  clear m6 o6
  have m7 := kn_len_rd (dc := dc) (x := x) (A := LpWords t.regs.r14.toBitVec (BitVec.ofInt 32 ((n : Int) - 8)) (tailW n)) (R := R) (ra := ra) (t := t) (q := qSt q c0 t0)
    (g := g) (r := s.regs.rsp.toBitVec) (ks := ks) (ns := ns) (S := s.regs.r14.toBitVec) (idx := i) (congrArg _ h14) hT.ln hi
  have o7 := RdOK.of_wr (kn_len_ok hN hi)
  xstep 1
  clear m7 o7
  have hk1 : ks[slot 12 (win x.L (off x.ls j + P.length))]? = some (win x.L (off x.ls j + P.length)) := by
    have hb : i.toNat < ks.length := by rw [hT.lk]; exact hi
    rw [← hs, List.getElem?_eq_getElem hb]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at e6
    exact congrArg some e6.symm
  have hn1 : ns[slot 12 (win x.L (off x.ls j + P.length))]? = some (ns.getD i.toNat 0#32) := by
    have hb : i.toNat < ns.length := by rw [hT.ln]; exact hi
    rw [← hs, List.getElem?_eq_getElem hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  obtain ⟨dg, v2, hd7, hdn, hNN⟩ := (hT.look hz hk1 hn1).at (by omega)
  xrun hk stops ["ps_plain__kp_name"]
  xcut (.name g bi P dg v2)
  · refine ⟨h0.same, hNm, ⟨hW2, hnl2, a5⟩, hNN.pos, hd7, hNN, ?_⟩
    rw [hdn]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · exact kn_close hT hz hm

end ConLecheX86.F2.Prove.F1.PsLines2

end ConLecheX86.Plain
