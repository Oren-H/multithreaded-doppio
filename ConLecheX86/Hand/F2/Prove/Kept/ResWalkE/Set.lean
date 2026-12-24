import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Kids

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.Kept.Fresh.E
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

variable [XHost]

set_option maxHeartbeats 1000000 in
/-- **The entry**: the guard and the tag. -/
theorem r_set {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) :
    (cuts n x R ra t).Region (SetOut x R ra t) .set := by
  xenter hk
  obtain ⟨hr, hp, hdf⟩ := hpre
  obtain ⟨⟨hdi, hwf, har, hname, hl0, hl1, hdec, hlim, hn⟩, hnew, ⟨hwB, hrS, hstk, hkw⟩, hal, -, hax, -⟩ := hp
  simp only [MachineData.noMem] at hdi hn hwB hrS hstk hkw
  obtain ⟨v, hv⟩ := viewE_of_decodeE hdec
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hhdr, hfld⟩ := har.node x.h ent hent
  have hhdr' : HdrOK (hdrAt x.us s.regs.rdi.toBitVec.toNat) ent.node ent.hdr (x.vis.contains x.h) := by rw [hr, hdi]; exact hhdr
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hw3 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; omega
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := by rw [hr]; exact hwB
  have hS : RdOK s.regs.r14.toBitVec 4096 := by rw [hr]; exact hrS
  have hcap32 : x.us.length ≤ 2 ^ 32 := by omega
  have hdi' : s.regs.rdi.toBitVec.toNat = x.h := by rw [hr]; exact hdi
  try simp only [Handle] at hdi hdi' hs1 hs2
  have hix : s.regs.rdi.toBitVec.toNat < x.us.length := by omega
  have hst : s.regs.rsp.toBitVec.ult x.lim = false → Static n x t := fun hg =>
    ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, by rw [hr] at hg; simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg, hnew, hal, hdi, hkw⟩
  show wpS _ _ _ _ (Satisfies (OutMem x R ra t x.us))
  unfold OutMem rwCells
  rw [← hr]
  xrun hk
  ·
    xend
    refine .inr (.inr ⟨?_, rfl, ?_⟩)
    · exact ⟨GiveUp.exhausted, by rw [hr], by rw [hr], hdf, ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact any_front (Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm)
  · rename_i htag
    have ht := tag_of2 hhdr' (k := 5) (by decide) htag
    rw [hentv] at ht
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv (.inl rfl) hdec
    xcut (.two f a)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], by rw [hr]; exact hax⟩, hst (by assumption), ⟨_, hv, .inl rfl⟩, hf, ha, hdf', hda, hfld.1, hfld.2⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  · rename_i htag
    have ht := tag_of2 hhdr' (k := 4) (by decide) htag
    rw [hentv] at ht
    obtain ⟨c, us, rfl⟩ : ∃ c us, v = .const c us := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    obtain ⟨hc, hdn⟩ := dec_const hv hdec
    xcut (.const c us)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], by rw [hr]; exact hax⟩, hst (by assumption), hv, hc, hdn, u64At_lo_pack hfld (by simp only [Handle] at hc; omega)⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  · rename_i htag
    have ht := tag_of2 hhdr' (k := 6) (by decide) htag
    rw [hentv] at ht
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .lam f a := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv (.inr (.inl rfl)) hdec
    xcut (.two f a)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], by rw [hr]; exact hax⟩, hst (by assumption), ⟨_, hv, .inr (.inl rfl)⟩, hf, ha, hdf', hda, hfld.1, hfld.2⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  · rename_i htag
    have ht := tag_of2 hhdr' (k := 7) (by decide) htag
    rw [hentv] at ht
    obtain ⟨f, a, rfl⟩ : ∃ f a, v = .forallE f a := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv (.inr (.inr rfl)) hdec
    xcut (.two f a)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], by rw [hr]; exact hax⟩, hst (by assumption), ⟨_, hv, .inr (.inr rfl)⟩, hf, ha, hdf', hda, hfld.1, hfld.2⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  · rename_i htag
    have ht := tag_of2 hhdr' (k := 2) (by decide) htag
    rw [hentv] at ht
    obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    obtain ⟨hty, hdt⟩ := dec_fvar hv hdec
    have hi : i < 2 ^ 32 := by
      have := hwf.fits x.h ent hent
      rw [hentv] at this
      simpa [Node.fits] using this
    have hrw : crGo { x.st with res := {} } x.V x.lN x.lS {} x.h x.vis = seqW (Kid x ty x.vis) fun vis => some (true, vis.insert x.h) := crGo_fvar (st := { x.st with res := {} }) hnew hv hty
    xcut (.one ty)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], by rw [hr]; exact hax⟩, hst (by assumption), hty, fvar_room (hst (by assumption)) hv, hdt, (u64At_pack hfld hi (by simp only [Handle] at hty; omega)).2, fun vis' h => by unfold RwRes; rw [hrw, h, seqW_true],
        fun vis' h => by unfold RwRes; rw [hrw, h, seqW_false]⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  · rename_i htag
    have ht := tag_of2 hhdr' (k := 11) (by decide) htag
    rw [hentv] at ht
    obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    obtain ⟨he, hsn, hdn, hde⟩ := dec_proj hv hdec
    xcut (.proj sn i e)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], by rw [hr]; exact hax⟩, hst (by assumption), hv, he, hsn, hdn, hde, (u64At_pack hfld.1 (by simp only [Handle] at hsn; omega) (by simp only [Handle] at he; omega)).1,
        (u64At_pack hfld.1 (by simp only [Handle] at hsn; omega) (by simp only [Handle] at he; omega)).2⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  · rename_i htag
    have ht := tag_of2 hhdr' (k := 8) (by decide) htag
    rw [hentv] at ht
    obtain ⟨ty, w, b, rfl⟩ : ∃ ty w b, v = .letE ty w b := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    obtain ⟨h1, h2, h3, d1, d2, d3⟩ := dec_let hv hdec
    xcut (.lt ty w b)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], by rw [hr]; exact hax⟩, hst (by assumption), hv, h1, h2, h3, d1, d2, d3, (u64At_pack hfld.1 (by simp only [Handle] at h1; omega) (by simp only [Handle] at h2; omega)).1,
        (u64At_pack hfld.1 (by simp only [Handle] at h1; omega) (by simp only [Handle] at h2; omega)).2, u64At_lo_pack hfld.2 (by simp only [Handle] at h3; omega)⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  · rename_i htag
    have ht := tag_of2 hhdr' (k := 9) (by decide) htag
    rw [hentv] at ht
    obtain ⟨w, rfl⟩ : ∃ w, v = .natLit w := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    xcut (.nat w)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], by rw [hr]; exact hax⟩, hst (by assumption), hv⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  · rename_i htag
    have ht := tag_of2 hhdr' (k := 10) (by decide) htag
    rw [hentv] at ht
    obtain ⟨w, rfl⟩ : ∃ w, v = .strLit w := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    xcut (.str w)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], by rw [hr]; exact hax⟩, hst (by assumption), hv, ConLecheX86.F2.Store.lit_hi hfld (ConLecheX86.F2.Store.lit_bounds hwf hv).2.2⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  · rename_i htag
    have ht := tag_of2 hhdr' (k := 1) (by decide) htag
    rw [hentv] at ht
    obtain ⟨i, rfl⟩ : ∃ i, v = .bvar i := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    xcut (.leaf x.vis x.us)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], by rw [hr]; exact hax⟩, hst (by assumption), crGo_bvar (st := { x.st with res := {} }) hnew hv, Marks.refl har⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  · rename_i htag
    have ht := tag_of2 hhdr' (k := 3) (by decide) htag
    rw [hentv] at ht
    obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by cases v <;> simp [tagOf] at ht ⊢
    rw [hentv] at hfld
    xcut (.leaf x.vis x.us)
    · exact ⟨⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], hdf, by rw [hr], by rw [hr]; exact hax⟩, hst (by assumption), crGo_sort (st := { x.st with res := {} }) hnew hv, Marks.refl har⟩
    · unfold OutMem rwCells; rw [← hr]; xsep hm
  ·
    xend
    refine .inr (.inr ⟨?_, rfl, ?_⟩)
    · exact ⟨GiveUp.exhausted, by rw [hr], by rw [hr], hdf, ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact any_front (Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm)

end ConLecheX86.F2.Prove.Kept.Fresh.E
