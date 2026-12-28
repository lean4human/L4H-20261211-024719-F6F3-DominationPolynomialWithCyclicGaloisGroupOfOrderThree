import Family
open Finset
namespace DomTrace
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
open Classical in
noncomputable def live : Finset V := univ.filter (fun v => ∃ u, G.Adj v u)
open Classical in
noncomputable def bad : Finset (Finset V) :=
  ((live G).powersetCard 2).filter fun T => ¬hit G Tᶜ

lemma witness {T : Finset V} (h : T ∈ bad G) :
    ∃ x y : V, T = {x,y} ∧ G.Adj x y ∧ ∀ z, G.Adj x z → z = y := by
  classical
  obtain ⟨m,e⟩ := mem_filter.mp h
  obtain ⟨u,t⟩ := mem_powersetCard.mp m
  unfold hit at e
  push Not at e
  obtain ⟨x,hx,f⟩ := e
  have a : x ∈ T := by simpa using hx
  obtain ⟨y,hy⟩ := (mem_filter.mp (u a)).2
  have ymem (z : V) (hz : G.Adj x z) : z ∈ T := by
    by_contra j
    exact f z (mem_compl.mpr j) hz
  have eq : T = {x,y} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr (ymem y hy))) ?_
    simp [t,hy.ne]
  refine ⟨x,y,eq,hy,fun z hz => ?_⟩
  have hz' := ymem z hz
  rw [eq,mem_insert,mem_singleton] at hz'
  exact hz'.resolve_left hz.ne.symm

theorem remove : ∃ S ∈ sets G, S.card + (bad G).card = Fintype.card V := by
  classical
  choose x y ht ha hu using fun T : (bad G) => witness G T.property
  have inj : Function.Injective x := by
    intro T U e
    have f := ha U
    rw [← e] at f
    apply Subtype.ext
    rw [ht T,ht U,← e,hu T _ f]
  let R := univ.image x
  refine ⟨Rᶜ,mem_sets.mpr ?_,?_⟩
  · intro v
    by_cases h : v ∈ R
    · obtain ⟨T,_,rfl⟩ := mem_image.mp h
      right
      refine ⟨y T,mem_compl.mpr ?_,ha T⟩
      intro b
      obtain ⟨U,_,e⟩ := mem_image.mp b
      have k := (ha T).symm
      rw [← e] at k
      have eq : U = T := by
        apply Subtype.ext
        rw [ht U,ht T,← e,← hu U _ k,pair_comm]
      subst U
      exact (ha T).ne e
    exact Or.inl (mem_compl.mpr h)
  · have c : R.card = (bad G).card := by simp [R,card_image_of_injective _ inj]
    rw [← c,card_compl]
    have := card_le_univ R
    omega
end DomTrace
