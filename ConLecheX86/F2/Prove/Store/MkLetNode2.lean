import ConLecheX86.F2.Prove.Store.MkLetCuts2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store

namespace ConLecheX86.F2.Prove.Store.MkLet
open_if_ns ConLecheX86.Prove.Store.MkLet ConLecheX86.Prove.Store ConLecheX86.Prove

open ConLecheX86.F2.Prove.Store.BehindLet (placeL)

variable [XHost]

omit [XHost] in
/-- The hash of the let, from the two key words. -/
theorem hash_reg {x : Args} {d8 d3 : BitVec 64} (h1 : d8 = genW1 x.node) (h3 : d3 = genW3 x.node) :
    (d3 * 11400714819323198485#64 ^^^ d8 ^^^ 8#64) * 11400714819323198485#64 = genH64 x.node := by
  have h := genH64_fix (v := x.node) rfl
  have e : BitVec.ofNat 64 (tagOf x.node) = 8#64 := rfl
  rw [e] at h
  rw [h, h1, h3]

set_option maxHeartbeats 8000000 in
theorem r_new {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (n : Node) (hok : StoreImgOK2 x.st x.img) (hg : GenOKx x.st x.g) (hp : PayloadOK2 x.st x.img.us)
    (ht32 : x.ty < 2 ^ 32) (hv32 : x.v < 2 ^ 32) (hb32 : x.b < 2 ^ 32)
    (hdt : (x.st.decodeE x.ty).isSome) (hdv : (x.st.decodeE x.v).isSome) (hdb : (x.st.decodeE x.b).isSome) :
    (cuts x R ra t).Region (mkLetC.Outcome 0 x R ra t) (.new n) := by
  xenter hk
  obtain ⟨hkr, ⟨hy, hki⟩, hge⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩ := id hkr
  obtain ⟨⟨hS, hB, hA, hL, hP0⟩, hG⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, GenCells]
  rw [← h14, ← h15]
  obtain ⟨-, hk3⟩ := let_keys hdi hsi hdx ht32 hv32 hb32
  have hH := hash_reg hr8 hk3
  obtain ⟨ent, hent, hev⟩ := node?_eq_some hy
  have hspan := (hok.wf2.span _ _ hent).2
  rw [hev] at hspan
  have hspan' : x.y + n.units ≤ x.st.top := hspan
  have hpl : x.y + n.units + (x.y + n.units) % 2 = placeU x.st.top x.node := by
    show _ = x.st.top + x.st.top % 2
    have hge' : x.st.top ≤ x.y + n.units + (x.y + n.units) % 2 := hge
    omega
  have habs := BehindLet.none_of_top hok.wf2 hy hge
  xstep 10
  rw [hH]
  have h10 := hash32_reg (v := x.node) rfl
  rw [h10]
  clear h10 hH
  generalize hZ : BitVec.ofNat 64 (hash32 x.node) = Z
  generalize genH64 x.node = H
  xrun hk
  ·
    xend; exact mk_exh hsp h14 h15 hdf hkept hm
  · have hroom : (BitVec.ofNat 64 x.img.limit).ult (BitVec.ofNat 64 x.img.top + 9#64 &&& 18446744073709551614#64) =
        false := by assumption
    have hlimw : x.img.limit = x.img.us.length := hok.limit.trans hok.arena.len.symm
    have hcap : x.img.us.length ≤ 2 ^ 32 := by have := hok.wf2.cap_le; have := hok.arena.len; omega
    have htopc : x.img.top ≤ x.img.limit := by rw [hok.top, hok.limit]; exact hok.wf2.top_le
    have hroom8 : x.img.top + x.img.top % 2 + 8 ≤ x.img.us.length := by
      have h := GenChunkMk.ult_false hroom
      rw [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
      omega
    have htl : x.img.top < x.img.us.length := by omega
    have hplace := GenChunkMk.place_code (top := x.img.top) (by omega)
    have h9 : BitVec.ofNat 64 x.img.top + 9#64 &&& 18446744073709551614#64 =
        BitVec.ofNat 64 (x.img.top + x.img.top % 2 + 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [GenChunkMk.and_m2_toNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hT : (BitVec.ofNat 64 x.img.top).toNat = x.img.top := by rw [BitVec.toNat_ofNat]; omega
    have hroom' : placeU x.st.top x.node + 8 ≤ x.st.cap := by
      show x.st.top + x.st.top % 2 + 8 ≤ x.st.cap
      have := hok.top; have := hok.limit; omega
    have hTW : WrOK (s.regs.r15.toBitVec + BitVec.ofNat 64 x.img.top * 4#64) (4 * (x.img.us.length - x.img.top)) := by
      first
        | exact hP0.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hcap
        | (rw [h15]; exact hP0.2.unit (by rw [BitVec.toNat_ofNat]; omega) hok.floor (by omega) hcap)
    xrun hk
    rw [hplace]
    xcut (.node x.g)
    · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩, hZ.symm, rfl, rfl, rfl, hroom8, ?_⟩
      intro w hw hf
      have h := hok.new_let hg hp ⟨hdt, hdv, hdb⟩ habs hroom' hy hki hpl hw hf
      rw [← hok.top] at h
      exact h
    · rw [hT, h9, h14, h15] at hm
      simp only [StoreCells2, GenCells, Args.img1]
      xsep hm

attribute [local irreducible] ConLecheX86.Prove.Store.u64At in
set_option maxHeartbeats 8000000 in
theorem r_node {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (g' : GenImg) (hok : StoreImgOK2 x.st x.img)
    (ht32 : x.ty < 2 ^ 32) (hv32 : x.v < 2 ^ 32) (hb32 : x.b < 2 ^ 32)
    (hdt : (x.st.decodeE x.ty).isSome) (hdv : (x.st.decodeE x.v).isSome) (hdb : (x.st.decodeE x.b).isSome) :
    (cuts x R ra t).Region (mkLetC.Outcome 0 x R ra t) (.node g') := by
  xenter hk
  obtain ⟨hkr, hr10, hr9, hbase, hlg, hroom8, hfin⟩ := hpre
  obtain ⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hacc, hrs⟩ := id hkr
  obtain ⟨⟨hS, hB, hA, hL, hP0⟩, hG⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  simp only [StoreCells2, GenCells, Args.img1]
  rw [← h14, ← h15]
  have hcap : x.img.us.length ≤ 2 ^ 32 := by have := hok.wf2.cap_le; have := hok.arena.len; omega
  have htl : x.img.top < x.img.us.length := by omega
  have hbelow : ∀ {i : Nat}, (x.st.decodeE i).isSome → i < x.img.top := by
    intro i hi
    obtain ⟨ent, hent⟩ := Option.isSome_iff_exists.mp (ConLecheX86.Link.isSome_nodes_of_decodeE hi)
    have := lt_top_of_nodes hok.wf hent
    rw [hok.top]; exact this
  have hyt := hbelow hdt
  have hvt := hbelow hdv
  have hbt := hbelow hdb
  have hset : ∀ {i : Nat}, i < x.img.top → (x.img.us.set x.img.top 0#32).getD i 0#32 = x.img.us.getD i 0#32 :=
    fun hi => getD_set_ne2 (by omega)
  have hLs : (x.img.us.set x.img.top 0#32).length = x.img.us.length := List.length_set ..
  have hB' : RdOK s.regs.r15.toBitVec (4 * (x.img.us.set x.img.top 0#32).length) := by rw [hLs]; exact hB
  have hdi' : s.regs.rdi.toBitVec.toNat < (x.img.us.set x.img.top 0#32).length := by rw [hLs]; omega
  have hsi' : s.regs.rsi.toBitVec.toNat < (x.img.us.set x.img.top 0#32).length := by rw [hLs]; omega
  have hdx' : s.regs.rdx.toBitVec.toNat < (x.img.us.set x.img.top 0#32).length := by rw [hLs]; omega
  have hP9 : s.regs.r9.toBitVec.toNat = x.img.top + x.img.top % 2 := by rw [hr9, BitVec.toNat_ofNat]; omega
  have hP8 : s.regs.r9.toBitVec.toNat + 8 ≤ (x.img.us.set x.img.top 0#32).length := by rw [hLs, hP9]; exact hroom8
  have hTP : WrOK (s.regs.r15.toBitVec + s.regs.r9.toBitVec * 4#64) (4 * (x.img.us.length - (x.img.top + x.img.top % 2))) := by
    have h := hP0.2.unit (i := s.regs.r9.toBitVec) (g := x.img.top + x.img.top % 2) hP9 (Nat.le_trans hok.floor (Nat.le_add_right _ _)) (by omega) hcap
    first | exact h | (rw [h15]; exact h)
  xrun hk
  xend
  have hpl : placeU x.img.top x.node = x.img.top + x.img.top % 2 := rfl
  have hun : x.node.units = 8 := rfl
  have hdx3 : s.regs.rdx.toBitVec = genW3 x.node := (let_keys hdi hsi hdx ht32 hv32 hb32).2
  have e10 : BitVec.ofNat 64 (hash32 x.node) <<< 32 = BitVec.ofNat 64 (hash32 x.node * 2 ^ 32) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have := hash32_lt x.node; omega
  rw [hdi, hsi, hdx, hset hyt, hset hvt, hset hbt, hr10, e10] at hv
  obtain ⟨kc, hkc, ekc, hcl⟩ := hcLet_cls x.img.us x.ty x.v x.b
  have hwOK : HdrOK v x.node (hdrOf x.st x.node) (x.st.resOf x.node) := by
    rw [← hv]
    have H := hdrLet_ok hok.arena hdt hdv hdb ekc hkc
    have L := hdrLet_lt (hdrAt x.img.us x.ty) (hdrAt x.img.us x.v) (hdrAt x.img.us x.b) ekc hkc
    simp only [hdrAt, hdrLet_units] at H L
    exact HdrOK.or_high L H _ (hash32_lt _)
  have hfvrOK : FvrW v x.img.us x.node := by
    rw [← hv]
    have F := hdrLet_fvr x.img.us x.ty x.v x.b ekc hkc hcl
    have L := hdrLet_lt (hdrAt x.img.us x.ty) (hdrAt x.img.us x.v) (hdrAt x.img.us x.b) ekc hkc
    simp only [hdrAt, hdrLet_units] at F L
    exact FvrW.or_high L F _ (hash32_lt _)
  obtain ⟨st', hint, hok', hg', hp'⟩ := hfin v hwOK hfvrOK
  have hrx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r9.toBitVec)).toNat = x.img.top + x.img.top % 2 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hP9]; omega
  refine mk_ret st' (fixImg2 x.img x.node v) g'
    (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
    ⟨?_, hok', hg', hp', Grow2.fix x.img x.node v rfl, hbase, hlg, ?_, ?_⟩ ?_
  · show x.st.intern2 x.node = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r9.toBitVec)).toNat, st')
    rw [hrx]; exact hint
  · intro w hw2 _
    simp only [List.mem_singleton] at hw2
    subst hw2
    show u64At (fixWs2 x.img.us x.img.top x.node v)
      ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r9.toBitVec)).toNat + 2 * 2) = 0
    rw [hrx, ← hpl]
    exact fixWs2_w2 (by rw [hpl]; omega)
  · intro hlt
    have hlt' : x.img.top < placeU x.img.top x.node := by rw [hpl, ← hrx]; exact hlt
    exact fixWs2_pad hlt' htl
  · show m ⊨ _
    have e3 : x.img.top + x.img.top % 2 + 2 + 1 = x.img.top + x.img.top % 2 + 3 := rfl
    have e5 : x.img.top + x.img.top % 2 + 4 + 1 = x.img.top + x.img.top % 2 + 5 := rfl
    have e7 : x.img.top + x.img.top % 2 + 6 + 1 = x.img.top + x.img.top % 2 + 7 := rfl
    rw [hP9, e3, e5, e7, hr8, hdx3, hsp, h14, h15] at hm
    simp only [StoreCells2, GenCells]
    simp only [fixImg2, fixWs2, Node.words, ite_true]
    rw [hpl, hun]
    xsep hm

end ConLecheX86.F2.Prove.Store.MkLet
