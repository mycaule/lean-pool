/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.SequenceFunctors
public import LeanPool.FreeLimitCompletions.Algebraic

/-!
# The basic families are the generating families of the algebraic categories

Let `D` be a class of `w`-small types of limits and of colimits, not supposed to be small. Let `R`
be a category with objects in `Type (w + 1)` and homs in universe `w`, and `i : I → R` a family
indexed by a `w`-small set. Then `i` is basic if and only if it generates `R` under the limits and
colimits of `D` and `R` is algebraic. If `D` is `w`-small and `R` has its limits and colimits, the
second condition follows from the first one.

## The proof

The free constructions are only needed in a class of categories which is stable under them, and the
categories with a small presentation form such a class. The category `R`, being algebraic, is a
stage of a basic sequence. So the identity of `R` is lifted to a functor `Φ` from `R` to the last
category `S` of some basic sequence over `R` which starts with the free completion of `I`. The
isomorphisms `x ≅ Φ x` on `I` extend, one step after the other, to a transformation from the
identity of `S` to the composite `S ⥤ R ⥤ S`. It is invertible because `I` generates `S`, hence `S`
is equivalent to `R`.

## Main results

* `GoodClass.isDBasic_iff`: the theorem for a class of categories stable under the constructions;
* `isDBasic_iff`: the theorem;
* `isDBasic_iff_dGenerates`: the case of a small class `D`.

## References

* A. Grothendieck, lectures on topos theory, Buffalo (1973), unpublished: the notion of basic family
  and the question whether every generating family is basic
* G. M. Kelly, *Basic concepts of enriched category theory*, Reprints in Theory and Applications of
  Categories 10 (2005), Chapter 6
-/

@[expose] public section

universe w t t' u v u₀ v₀

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

section Unit

variable {R : Type u} [Category.{v} R] {Y Z W : Slice R}

/-- The arrow from the image of `y` to the image of `Φ y` defined by an arrow over `R`. -/
def Slice.unitAt (m : Y ⟶ Z) (Φ : R ⥤ Y.cat) {y : Y.cat}
    (w : (Slice.func m).obj y ⟶ (Slice.func m).obj (Φ.obj (Y.fn.obj y))) :
    (Slice.func m).obj y ⟶ (Φ ⋙ Slice.func m).obj (Z.fn.obj ((Slice.func m).obj y)) :=
  w ≫ (Slice.func m).map (Φ.map (m.iso.inv.app y))

theorem Slice.map_unitAt (m : Y ⟶ Z) {Φ : R ⥤ Y.cat} (q : Φ ⋙ Y.fn ≅ 𝟭 R) {y : Y.cat}
    {w : (Slice.func m).obj y ⟶ (Slice.func m).obj (Φ.obj (Y.fn.obj y))}
    (hw : Z.fn.map w = m.iso.hom.app y ≫ q.inv.app (Y.fn.obj y) ≫ m.iso.inv.app _) :
    Z.fn.map (Slice.unitAt m Φ w) =
      (isoWhiskerLeft Φ m.iso ≪≫ q).inv.app (Z.fn.obj ((Slice.func m).obj y)) := by
  have h₁ : Y.fn.map (Φ.map (m.iso.inv.app y)) ≫ m.iso.inv.app _ =
      m.iso.inv.app _ ≫ Z.fn.map ((Slice.func m).map (Φ.map (m.iso.inv.app y))) :=
    m.iso.inv.naturality (Φ.map (m.iso.inv.app y))
  have h₂ : m.iso.inv.app y ≫ q.inv.app _ = q.inv.app _ ≫ Y.fn.map (Φ.map (m.iso.inv.app y)) :=
    q.inv.naturality (m.iso.inv.app y)
  change Z.fn.map (w ≫ _) = q.inv.app _ ≫ m.iso.inv.app _
  rw [Functor.map_comp, hw]
  simp only [Category.assoc]
  rw [← h₁, ← reassoc_of% h₂]
  exact Iso.hom_inv_id_app_assoc _ _ _

/-- A transformation defined on `Z` gives one between functors restricted from `W`. -/
theorem Slice.exists_unit {m₁ : Y ⟶ Z} {m₂ : Z ⟶ W} {m : Y ⟶ W} (h : m₁ ≫ m₂ = m) (Φ : R ⥤ Y.cat)
    {I : Type v} (β : I → Y.cat) (w : ∀ x, β x ⟶ Φ.obj (Y.fn.obj (β x)))
    (ε : 𝟭 _ ⋙ Slice.func m₂ ⟶ (Z.fn ⋙ Φ ⋙ Slice.func m₁) ⋙ Slice.func m₂)
    (hε : ∀ x, ε.app ((Slice.func m₁).obj (β x)) =
      (Slice.func m₂).map (Slice.unitAt m₁ Φ ((Slice.func m₁).map (w x)))) :
    ∃ ε' : Slice.func m₂ ⋙ 𝟭 _ ⟶ Slice.func m₂ ⋙ (W.fn ⋙ Φ ⋙ Slice.func m), ∀ x
      (hx : (Slice.func m₂).obj ((Slice.func m₁).obj (β x)) = (Slice.func m).obj (β x)),
      ε'.app ((Slice.func m₁).obj (β x)) ≫ (W.fn ⋙ Φ ⋙ Slice.func m).map (eqToHom hx) =
        (𝟭 _).map (eqToHom hx) ≫ Slice.unitAt m Φ ((Slice.func m).map (w x)) := by
  subst h
  refine ⟨ε ≫ whiskerRight m₂.iso.inv (Φ ⋙ Slice.func m₁ ⋙ Slice.func m₂), fun x hx => ?_⟩
  refine (congrArg (_ ≫ ·)
    ((W.fn ⋙ Φ ⋙ Slice.func (m₁ ≫ m₂)).map_id ((Slice.func (m₁ ≫ m₂)).obj (β x)))).trans ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine (congrArg (· ≫ _) (hε x)).trans ?_
  let F := Slice.func m₂
  change F.map ((Slice.func m₁).map (w x) ≫ (Slice.func m₁).map (Φ.map (m₁.iso.inv.app (β x)))) ≫
    F.map ((Slice.func m₁).map (Φ.map (m₂.iso.inv.app _))) = F.map ((Slice.func m₁).map (w x)) ≫
      F.map ((Slice.func m₁).map (Φ.map (m₁.iso.inv.app (β x) ≫ m₂.iso.inv.app _)))
  rw [Φ.map_comp]
  simp only [Functor.map_comp, Category.assoc]

end Unit

section

variable {D : ShapeClass.{v, t}} {I : Type v} {R : Type (v + 1)} [Category.{v} R] {i : I → R}

attribute [local instance] BasicSequence.linearOrder BasicSequence.orderBot
  BasicSequence.orderTop

theorem IsDBasic.hasDLimits (h : IsDBasic D i) : HasDLimits D R := by
  obtain ⟨s⟩ := h
  have h := s.hasDLimits ⊤
  exact ⟨fun k => have := h.hasLimitsOfShape k
      Adjunction.hasLimitsOfShape_of_equivalence s.equiv.inverse,
    fun k => have := h.hasColimitsOfShape k
      Adjunction.hasColimitsOfShape_of_equivalence s.equiv.inverse⟩

end

namespace Seq

open TransfiniteFunctors

variable {D : ShapeClass.{v, t}} {Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop}
  {R : Type (v + 1)} [Category.{v} R] {I : Type v} {i : I → R}

attribute [local instance] BasicSequence.linearOrder BasicSequence.orderBot
  BasicSequence.orderTop BasicSequence.succOrder BasicSequence.wellFoundedLT

/-- If `R` is algebraic and `i` generates it (`DGenerates`), then `𝟭 R` is lifted to an extension.
-/
theorem exists_section (hG : GoodClass D Good) [HasDLimits D R] (hi : DGenerates D i)
    (hR : IsDAlgebraic D R) (s : Seq D Good i) : ∃ (t : Seq D Good i) (_ : s ≤ t)
      (Φ : R ⥤ t.pt.cat), IsDFunctor D Φ ∧ Nonempty (Φ ⋙ t.pt.fn ≅ 𝟭 R) := by
  obtain ⟨I', i', ⟨B⟩⟩ := hR
  let b := B.stage ⊤
  have hb : Cellular.{v} D b := B.cellular ⊤
  have hE : IsDFunctor D B.equiv.functor := isDFunctor_equivalence _
  obtain ⟨t, ht, h⟩ := s.exists_all hG
    (fun x Y _ => ∃ y : Y.cat, Nonempty (Y.fn.obj y ≅ B.equiv.functor.obj (b x)))
    (fun x t r h h' ⟨y, ⟨e⟩⟩ => ⟨(Slice.func (State.hom h')).obj y,
      ⟨(State.hom h').iso.app y ≪≫ e⟩⟩) fun x t h => t.ext_object hG hi _
  choose y e using h
  obtain ⟨r, hr, T, q, r', hT, hq⟩ := t.ext_functor hG hb B.equiv.functor hE y fun x => (e x).some
  have : IsIso q := Slice.isIso_of_lift hb.dGenerates r.isDFunctor_fn hE hT q r' hq
  exact ⟨r, ht.trans hr, B.equiv.inverse ⋙ T,
    (isDFunctor_equivalence B.equiv.inverse).comp D hT,
    ⟨isoWhiskerLeft B.equiv.inverse (asIso q) ≪≫ B.equiv.counitIso⟩⟩

/-- Isomorphisms of `R` between images of objects can be lifted. -/
theorem ext_iso (hG : GoodClass D Good) [HasDLimits D R] (s : Seq D Good i) {κ : Type v}
    (a b : κ → s.pt.cat) (u : ∀ k, s.pt.fn.obj (a k) ≅ s.pt.fn.obj (b k)) : s.Ext fun Y m =>
      ∃ γ : ∀ k, (Slice.func m).obj (a k) ⟶ (Slice.func m).obj (b k), (∀ k, IsIso (γ k)) ∧
        ∀ k, Y.fn.map (γ k) = m.iso.hom.app (a k) ≫ (u k).hom ≫ m.iso.inv.app (b k) := by
  obtain ⟨t, ht, γ, hγ⟩ := s.ext_adjoin hG a b fun k => (u k).hom
  obtain ⟨r, hr, h⟩ := t.ext_invert hG γ fun k => by
    rw [hγ]
    infer_instance
  refine .trans ht ⟨r, hr, fun k => (Slice.func (State.hom hr)).map (γ k), h, fun k => ?_⟩
  refine (Slice.map_func (State.hom hr) (γ k)).trans ?_
  rw [hγ]
  change _ = ((State.hom hr).iso.hom.app _ ≫ (State.hom ht).iso.hom.app _) ≫ (u k).hom ≫
    (State.hom ht).iso.inv.app _ ≫ (State.hom hr).iso.inv.app _
  simp only [Category.assoc]

/-- There are longer extensions. -/
theorem exists_longer (hG : GoodClass D Good) [HasDLimits D R] (s : Seq D Good i) :
    ∃ (t : Seq D Good i) (_ : s ≤ t), s.len < t.len := by
  obtain ⟨R', _, F, hR', h⟩ := hG.rules.equalisation s.pt.cat PEmpty (fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) s.good
  obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift R s.pt.fn s.isDFunctor_fn fun k => k.elim
  obtain ⟨t, ht, h', -⟩ := s.exists_step (Y := ⟨Cat.of R', r⟩) ⟨F.toCatHom, e⟩ h.hasDLimits hr hR'
    h.isDFunctor (.inr (.inl ⟨_, _, _, _, _, h⟩))
  exact ⟨t, ht, h' ▸ Order.lt_succ _⟩

/-- A transformation at a limit stage is defined by transformations on earlier stages, which are
compatible on the image of `I`. -/
theorem exists_trans_limit {s : Seq D Good i} {β : I → s.pt.cat} (r : Seq D Good i) (h : s ≤ r)
    (hβ : s.IsBase β) (hl : Order.IsSuccLimit r.len)
    {H H' : r.pt.cat ⥤ r.pt.cat} (hH : IsDFunctor D H) (hH' : IsDFunctor D H')
    (σ : ∀ x, H.obj ((Slice.func (State.hom h)).obj (β x)) ⟶
      H'.obj ((Slice.func (State.hom h)).obj (β x)))
    (hσ : ∀ k < r.len, ∃ (r' : Seq D Good i) (h₁ : s ≤ r') (h₂ : r' ≤ r), k ≤ r'.len ∧
      ∃ ε : Slice.func (State.hom h₂) ⋙ H ⟶ Slice.func (State.hom h₂) ⋙ H', ∀ x
        (hx : (Slice.func (State.hom h₂)).obj ((Slice.func (State.hom h₁)).obj (β x)) =
          (Slice.func (State.hom h)).obj (β x)),
        ε.app ((Slice.func (State.hom h₁)).obj (β x)) ≫ H'.map (eqToHom hx) =
          H.map (eqToHom hx) ≫ σ x) :
    ∃ τ : H ⟶ H', ∀ x, τ.app ((Slice.func (State.hom h)).obj (β x)) = σ x := by
  obtain ⟨B, hB, hB', hB''⟩ := hβ r h
  have hc := r.cond r.len le_rfl
  have : Nonempty (Set.Iio r.len) := ⟨⟨0, hl.bot_lt⟩⟩
  have := r.hasDLimits
  let ι (k : Set.Iio r.len) : Set.Iic r.len := ⟨k.val, Set.mem_Iic.2 (le_of_lt k.property)⟩
  let top : Set.Iic r.len := ⟨r.len, Set.self_mem_Iic⟩
  let f (k : Set.Iio r.len) : ι k ⟶ top := homOfLE (ι k).property
  have ht (x : I) : B top x = (Slice.func (State.hom h)).obj (β x) := hB'' r.len le_rfl h x
  have key (k : Set.Iio r.len) : ∃ ε : Slice.func (r.Φ.map (f k)) ⋙ H ⟶
      Slice.func (r.Φ.map (f k)) ⋙ H', ∀ x (hx : (Slice.func (r.Φ.map (f k))).obj (B (ι k) x) =
        (Slice.func (State.hom h)).obj (β x)),
        ε.app (B (ι k) x) ≫ H'.map (eqToHom hx) = H.map (eqToHom hx) ≫ σ x := by
    obtain ⟨_, h₁, ⟨j, hj, rfl⟩, hk, ε, hε⟩ := hσ k.val k.property
    let g : ι k ⟶ ⟨j, Set.mem_Iic.2 hj⟩ := homOfLE hk
    have e : r.Φ.map (f k) = r.Φ.map g ≫ State.hom (r.res_le j hj) := by
      rw [State.hom_res]
      exact r.Φ.map_comp g (homOfLE hj)
    have hz (x : I) : (Slice.func (r.Φ.map g)).obj (B (ι k) x) =
      (Slice.func (State.hom h₁)).obj (β x) := (hB' g x).trans (hB'' j hj h₁ x)
    have hε' (x : I) (z) (hz : z = (Slice.func (State.hom h₁)).obj (β x))
        (hx : (Slice.func (State.hom (r.res_le j hj))).obj z =
          (Slice.func (State.hom h)).obj (β x)) :
        ε.app z ≫ H'.map (eqToHom hx) = H.map (eqToHom hx) ≫ σ x := by
      subst hz
      exact hε x hx
    rw [e]
    exact ⟨whiskerLeft (Slice.func (r.Φ.map g)) ε, fun x hx => hε' x _ (hz x) hx⟩
  choose ε hε using key
  let F := lt (resLE le_rfl r.Φ) ⋙ Slice.forget
  let b (k : Set.Iio r.len) : I → F.obj k := B (ι k)
  have hb {k l : Set.Iio r.len} (f : k ⟶ l) (x : I) : (F.map f).toFunctor.obj (b k x) = b l x :=
    hB' (homOfLE (leOfHom f) : ι k ⟶ ι l) x
  refine (hc.limit hl).exists_trans (b := b)
    (fun f => SeqCond.isDFunctor_map (fun l hl => r.cond l hl.le) f)
    (.ofCocone _ b (fun x => (Slice.func (State.hom h)).obj (β x)) hb
      fun k x => (hB' (f k) x).trans (ht x))
    (fun k => (hB _).dGenerates) hH hH' (fun k => ?_) σ fun k x => ?_
  · exact ⟨fun y => (ε k).app y, fun y z a => by
      have h₁ := coconeFunctor_map_ι (Slice.forget.mapCocone
        (TransfiniteFunctors.top (resLE le_rfl r.Φ))) k a
      exact (congrArg (fun m => H.map m ≫ (ε k).app z) h₁).trans (((ε k).naturality a).trans
        (congrArg (fun m => (ε k).app y ≫ H'.map m) h₁).symm)⟩
  · exact hε k x ((hB' (f k) x).trans (ht x))

end Seq

open TransfiniteFunctors in
/-- Let `Good` be a class of categories which contains the free completions of the small sets and is
stable under the steps, the 2-colimits of small well-ordered chains and the equivalences. Then `i :
I → R` is basic if and only if it generates `R` and `R` is algebraic. The category `R` itself is not
supposed to be in the class. -/
theorem GoodClass.isDBasic_iff {D : ShapeClass.{v, t}}
    {Good : ∀ (R : Type (v + 1)) [Category.{v} R], Prop} (hG : GoodClass D Good)
    {R : Type (v + 1)} [Category.{v} R] {I : Type v} (i : I → R) :
    IsDBasic D i ↔ DGenerates D i ∧ IsDAlgebraic D R := by
  refine ⟨fun h => ⟨h.dGenerates, I, i, h⟩, fun ⟨hi, hR⟩ => ?_⟩
  have : HasDLimits D R := by
    obtain ⟨_, _, h⟩ := hR
    exact h.hasDLimits
  obtain ⟨s₀⟩ := Seq.exists_start hG i
  obtain ⟨t₀, -, Φ₀, hΦ₀, ⟨q₀⟩⟩ := s₀.exists_section hG hi hR
  obtain ⟨β₀, hβ₀⟩ := t₀.exists_base
  -- the isomorphisms on the image of `I`
  obtain ⟨t, ht, w₀, hw₀, hw₀'⟩ := t₀.ext_iso hG β₀ (fun x => Φ₀.obj (t₀.pt.fn.obj (β₀ x)))
    fun x => (q₀.app _).symm
  let β (x : I) := (Slice.func (State.hom ht)).obj (β₀ x)
  have hβ : t.IsBase β := hβ₀.hom ht
  let Φ := Φ₀ ⋙ Slice.func (State.hom ht)
  let q : Φ ⋙ t.pt.fn ≅ 𝟭 R := isoWhiskerLeft Φ₀ (State.hom ht).iso ≪≫ q₀
  let w (x : I) : β x ⟶ Φ.obj (t.pt.fn.obj (β x)) := Slice.unitAt (State.hom ht) Φ₀ (w₀ x)
  have hw (x : I) : t.pt.fn.map (w x) = q.inv.app (t.pt.fn.obj (β x)) :=
    Slice.map_unitAt _ q₀ (hw₀' x)
  have hwi (x : I) : IsIso (w x) := by
    have := hw₀ x
    dsimp only [w, Slice.unitAt]
    infer_instance
  -- their extension, one step after the other
  let q' {r : Seq D Good i} (h : t ≤ r) : (Φ ⋙ Slice.func (State.hom h)) ⋙ r.pt.fn ≅ 𝟭 R :=
    isoWhiskerLeft Φ (State.hom h).iso ≪≫ q
  let w' {r : Seq D Good i} (h : t ≤ r) (x : I) :=
    Slice.unitAt (State.hom h) Φ ((Slice.func (State.hom h)).map (w x))
  have hw' {r : Seq D Good i} (h : t ≤ r) (x : I) :
      r.pt.fn.map (w' h x) = (q' h).inv.app (r.pt.fn.obj ((Slice.func (State.hom h)).obj (β x))) :=
    Slice.map_unitAt _ q ((Slice.map_func _ _).trans (by rw [hw]))
  have hΦ {r : Seq D Good i} (h : t ≤ r) :
      IsDFunctor D (r.pt.fn ⋙ Φ ⋙ Slice.func (State.hom h)) :=
    r.isDFunctor_fn.comp D ((hΦ₀.comp D (Seq.isDFunctor_hom ht)).comp D (Seq.isDFunctor_hom h))
  have step (r : {r : Seq D Good i // t ≤ r}) : ∃ (r' : {r : Seq D Good i // t ≤ r})
      (h' : r.val ≤ r'.val), r.val.len < r'.val.len ∧
        Slice.Extends (T := 𝟭 _) (T' := r.val.pt.fn ⋙ Φ ⋙ Slice.func (State.hom r.property))
          (fun x => (Slice.func (State.hom r.property)).obj (β x)) (w' r.property) r'.val.pt
            (State.hom h') := by
    obtain ⟨r, h⟩ := r
    obtain ⟨r', h', hε⟩ := r.ext_trans hG (hβ.hom h).cellular (𝟭 _)
      (r.pt.fn ⋙ Φ ⋙ Slice.func (State.hom h)) (isDFunctor_id D _) (hΦ h)
      (whiskerLeft r.pt.fn (q' h).inv) (w' h) (hw' h)
    obtain ⟨r'', h'', hl⟩ := r'.exists_longer hG
    refine ⟨⟨r'', h.trans (h'.trans h'')⟩, h'.trans h'', (State.len_le h').trans_lt hl, ?_⟩
    rw [State.hom_trans h' h'']
    exact hε.comp _
  choose N hN hN' hN'' using step
  let S (n : ℕ) : {r : Seq D Good i // t ≤ r} := N^[n] ⟨t, le_rfl⟩
  have hS (n : ℕ) : S (n + 1) = N (S n) := Function.iterate_succ_apply' N n _
  have hS' : Monotone S := monotone_nat_of_le_succ fun n => by
    rw [hS]
    exact hN (S n)
  obtain ⟨W, hW, hW'⟩ := State.exists_bound hG.exists_limit
    (fun n : ULift.{v} ℕ => (S n.down).val) fun a b =>
      (le_total a.down b.down).imp (fun h => hS' h) fun h => hS' h
  have hlt (n : ℕ) : (S n).val.len < W.len :=
    (hN' (S n)).trans_le (hS n ▸ State.len_le (hW' ⟨n + 1⟩))
  have hex {k : Ordinal.{v}} (hk : k < W.len) : ∃ n, k < (S n).val.len := by
    rw [hW] at hk
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hk
    exact ⟨n.down, hn⟩
  have hl : Order.IsSuccLimit W.len := by
    refine ⟨fun h => h.not_lt (hlt 0), fun k hk => ?_⟩
    obtain ⟨n, hn⟩ := hex hk.lt
    exact hk.2 hn (hlt n)
  -- the limit
  have h : t ≤ W := (S 0).property.trans (hW' ⟨0⟩)
  obtain ⟨τ, hτ⟩ := Seq.exists_trans_limit W h hβ hl (isDFunctor_id D _) (hΦ h) (w' h) fun k hk =>
      by
    obtain ⟨n, hn⟩ := hex hk
    have hle : (N (S n)).val ≤ W := hS n ▸ hW' ⟨n + 1⟩
    have hε := (hN'' (S n)).comp (State.hom hle)
    rw [← State.hom_trans (hN (S n)) hle] at hε
    obtain ⟨ε, hε⟩ := hε
    exact ⟨(S n).val, (S n).property, (hN (S n)).trans hle, hn.le,
      Slice.exists_unit (State.hom_trans _ _).symm Φ β w ε hε⟩
  have : IsIso τ := (hβ.hom h).cellular.dGenerates.isIso (isDFunctor_id D _) (hΦ h) τ fun x => by
    rw [hτ]
    dsimp only [w', Slice.unitAt]
    infer_instance
  exact Seq.isDBasic W (CategoryTheory.Equivalence.mk W.pt.fn (Φ ⋙ Slice.func (State.hom h))
    (asIso τ) (q' h)).isEquivalence_functor

/-! ## The good class -/

section Good

variable {D : ShapeClass.{w, w + 1}} {R R' : Type (w + 1)} [Category.{w} R] [Category.{w} R']

variable (D) in
/-- The categories with a small presentation contain the free completions of the small sets, and
they are stable under the steps, the 2-colimits of small well-ordered chains and the equivalences.
The class `D` is not supposed to be small. -/
theorem goodClass_hasSmallPresentation : GoodClass D (fun R _ => HasSmallPresentation D R) where
  rules := hasRules_hasSmallPresentation D
  chain _ _ _ _ _ Ψ _ hΨ hΨ' := exists_isBicolimitD_hasSmallPresentation Ψ hΨ hΨ'
  of_equiv e h := h.of_equivalence e

end Good

/-! ## Independence of the index of the class -/

section Change

/-- Two classes which give the same categories and the same functors. -/
structure SameLimits (D : ShapeClass.{w, t}) (D' : ShapeClass.{w, t'}) : Prop where
  hasDLimits (C : Type (w + 1)) [Category.{w} C] : HasDLimits D C → HasDLimits D' C
  hasDLimits' (C : Type (w + 1)) [Category.{w} C] : HasDLimits D' C → HasDLimits D C
  isDFunctor {C C' : Type (w + 1)} [Category.{w} C] [Category.{w} C'] {F : C ⥤ C'} :
    IsDFunctor D F → IsDFunctor D' F
  isDFunctor' {C C' : Type (w + 1)} [Category.{w} C] [Category.{w} C'] {F : C ⥤ C'} :
    IsDFunctor D' F → IsDFunctor D F

variable {D : ShapeClass.{w, t}} {D' : ShapeClass.{w, t'}}

theorem SameLimits.symm (h : SameLimits D D') : SameLimits D' D :=
  ⟨h.hasDLimits', h.hasDLimits, h.isDFunctor', h.isDFunctor⟩

variable (D) in
theorem sameLimits_normal : SameLimits D D.normal :=
  ⟨fun _ _ => hasDLimits_normal_iff.2, fun _ _ => hasDLimits_normal_iff.1,
    isDFunctor_normal_iff.2, isDFunctor_normal_iff.1⟩

variable {R R' : Type (w + 1)} [Category.{w} R] [Category.{w} R']

theorem IsFreeCompletion.change (hD : SameLimits D D') {A : Type u₀} [Category.{v₀} A] {j : A ⥤ R}
    (h : IsFreeCompletion D j) : IsFreeCompletion D' j where
  hasDLimits := hD.hasDLimits _ h.hasDLimits
  exists_lift C _ hC G := by
    have := hD.hasDLimits' C hC
    obtain ⟨r, hr, e⟩ := h.exists_lift C G
    exact ⟨r, hD.isDFunctor hr, e⟩
  bijective C _ hC r r' hr hr' :=
    have := hD.hasDLimits' C hC
    h.bijective C r r' (hD.isDFunctor' hr) (hD.isDFunctor' hr')

theorem IsStep.change (hD : SameLimits D D') {F : R ⥤ R'} (h : IsStep D F) : IsStep D' F := by
  obtain ⟨κ, s, h⟩ | ⟨κ, a, b, f, g, h⟩ | ⟨κ, a, b, γ, h⟩ := h
  · refine .inl ⟨κ, s, hD.hasDLimits _ h.hasDLimits, hD.isDFunctor h.isDFunctor, h.isIso_map,
      fun C _ hC ψ hψ hs => ?_, fun C _ hC r r' hr hr' => ?_⟩
    · have := hD.hasDLimits' C hC
      obtain ⟨r, hr, e⟩ := h.exists_lift C ψ (hD.isDFunctor' hψ) hs
      exact ⟨r, hD.isDFunctor hr, e⟩
    · have := hD.hasDLimits' C hC
      exact h.bijective C r r' (hD.isDFunctor' hr) (hD.isDFunctor' hr')
  · refine .inr (.inl ⟨κ, a, b, f, g, hD.hasDLimits _ h.hasDLimits, hD.isDFunctor h.isDFunctor,
      h.map_eq, fun C _ hC ψ hψ hs => ?_, fun C _ hC r r' hr hr' => ?_⟩)
    · have := hD.hasDLimits' C hC
      obtain ⟨r, hr, e⟩ := h.exists_lift C ψ (hD.isDFunctor' hψ) hs
      exact ⟨r, hD.isDFunctor hr, e⟩
    · have := hD.hasDLimits' C hC
      exact h.bijective C r r' (hD.isDFunctor' hr) (hD.isDFunctor' hr')
  · refine .inr (.inr ⟨κ, a, b, γ, hD.hasDLimits _ h.hasDLimits, hD.isDFunctor h.isDFunctor,
      fun C _ hC ψ β hψ => ?_, fun C _ hC r r' hr hr' => ?_, fun C _ hC r r' σ hr hr' => ?_⟩)
    · have := hD.hasDLimits' C hC
      obtain ⟨r, e, hr, he⟩ := h.exists_lift C ψ β (hD.isDFunctor' hψ)
      exact ⟨r, e, hD.isDFunctor hr, he⟩
    · have := hD.hasDLimits' C hC
      exact h.injective C r r' (hD.isDFunctor' hr) (hD.isDFunctor' hr')
    · have := hD.hasDLimits' C hC
      exact h.surjective C r r' σ (hD.isDFunctor' hr) (hD.isDFunctor' hr')

theorem IsBicolimitD.change (hD : SameLimits D D') {K : Type u₀} [Category.{v₀} K]
    {Ψ : K ⥤ Cat.{w, w + 1}} {G : Grothendieck Ψ ⥤ R} (h : IsBicolimitD D Ψ R G) :
    IsBicolimitD D' Ψ R G where
  hasDLimits := hD.hasDLimits _ h.hasDLimits
  isPseudoCocone := ⟨h.isPseudoCocone.1, fun k => hD.isDFunctor (h.isPseudoCocone.2 k)⟩
  exists_lift C _ hC G' hG' := by
    have := hD.hasDLimits' C hC
    obtain ⟨r, hr, e⟩ := h.exists_lift C G' ⟨hG'.1, fun k => hD.isDFunctor' (hG'.2 k)⟩
    exact ⟨r, hD.isDFunctor hr, e⟩
  bijective C _ hC r r' hr hr' :=
    have := hD.hasDLimits' C hC
    h.bijective C r r' (hD.isDFunctor' hr) (hD.isDFunctor' hr')

theorem IsDBasic.change (hD : SameLimits D D') {I : Type w} {i : I → R} (h : IsDBasic D i) :
    IsDBasic D' i := by
  obtain ⟨s⟩ := h
  exact ⟨{ s with
    hasDLimits := fun j => hD.hasDLimits _ (s.hasDLimits j)
    isDFunctor := fun f => hD.isDFunctor (s.isDFunctor f)
    isFreeCompletion := s.isFreeCompletion.change hD
    isStep := fun j hj => (s.isStep j hj).change hD
    isBicolimit := fun j hj => (s.isBicolimit j hj).change hD }⟩

end Change

/-! ## The theorem -/

/-- **The basic families of a category.** Let `D` be a class of `w`-small types of limits and of
colimits, not supposed to be small. Let `R` be a category with objects in `Type (w + 1)` and homs in
universe `w`, and let `i : I → R` be a family of objects indexed by a `w`-small set. Then `i` is
basic if and only if it generates `R` under the limits and colimits of `D` and `R` is algebraic,
that is, `R` has some basic family indexed by a `w`-small set. -/
theorem isDBasic_iff {D : ShapeClass.{w, t}} {R : Type (w + 1)} [Category.{w} R] {I : Type w}
    (i : I → R) : IsDBasic D i ↔ DGenerates D i ∧ IsDAlgebraic D R := by
  have h := sameLimits_normal D
  have h₁ {I' : Type w} (i' : I' → R) : IsDBasic D i' ↔ IsDBasic D.normal i' :=
    ⟨fun H => H.change h, fun H => H.change h.symm⟩
  have h₂ : IsDAlgebraic D R ↔ IsDAlgebraic D.normal R :=
    exists_congr fun I' => exists_congr fun i' => h₁ i'
  rw [h₁, h₂, ← dGenerates_normal_iff]
  exact (goodClass_hasSmallPresentation D.normal).isDBasic_iff i

theorem ShapeClass.IsSmall.normal {D : ShapeClass.{w, t}} (hD : D.IsSmall) : D.normal.IsSmall := by
  obtain ⟨_, _⟩ := hD
  exact ⟨small_of_surjective (f := fun k => (⟨_, k, rfl⟩ : D.normal.LimIndex))
      fun ⟨_, k, h⟩ => ⟨k, Subtype.ext h.symm⟩,
    small_of_surjective (f := fun k => (⟨_, k, rfl⟩ : D.normal.ColimIndex))
      fun ⟨_, k, h⟩ => ⟨k, Subtype.ext h.symm⟩⟩

/-- **If the class `D` is `w`-small, the basic families are the generating families.** Let `R` be a
category with objects in `Type (w + 1)`, homs in universe `w`, and the limits and colimits of `D`,
and let `i : I → R` be a family of objects indexed by a `w`-small set. Then `i` is basic if and only
if it generates `R` under the limits and colimits of `D`. -/
theorem isDBasic_iff_dGenerates {D : ShapeClass.{w, t}} (hD : D.IsSmall) {R : Type (w + 1)}
    [Category.{w} R] [HasDLimits D R] {I : Type w} (i : I → R) :
    IsDBasic D i ↔ DGenerates D i := by
  refine ⟨fun h => h.dGenerates D, fun h => (isDBasic_iff i).2 ⟨h, ?_⟩⟩
  have : HasDLimits D.normal R := hasDLimits_normal_iff.2 ‹_›
  obtain ⟨I', i', h'⟩ := (isDAlgebraic_iff_essentiallySmall hD.normal R).2 (h.essentiallySmall hD)
  exact ⟨I', i', h'.change (sameLimits_normal D).symm⟩

end

end LeanPool.FreeLimitCompletions
