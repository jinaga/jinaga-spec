#!/usr/bin/env bash
# Everything that must hold on every commit, in one command. Exits non-zero on
# the first failure. The randomized checks are scripts/audit.sh's.
#
#   scripts/verify.sh                      # Lean, vectors, mutants, TypeScript port
#   JINAGA_JS=/path/to/jinaga.js scripts/verify.sh
#   CASCADE_CORE=/path/to/jinaga-cascade-core scripts/verify.sh
#
# The TypeScript step runs only if a jinaga.js checkout is found (JINAGA_JS, or a
# sibling directory named jinaga.js); the cascade vectors run against
# @jinaga/cascade-core only if a checkout is found (CASCADE_CORE, or a sibling
# directory named jinaga-cascade-core).
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

echo "== Lean: definitions and proofs"
lake build

echo "== No sorry, no added axioms"
if grep -rnE "sorry|^axiom|native_decide" JinagaSpec; then
  echo "found a forbidden construct"; exit 1
fi
tmp="$(mktemp -d)"; printf 'import JinagaSpec\n#print axioms JinagaSpec.Policy.tupled_none\n#print axioms JinagaSpec.Rule.Names_none\n#print axioms JinagaSpec.Rule.names_none\n#print axioms JinagaSpec.admits_token_useless\n#print axioms JinagaSpec.denied_final_user\n#print axioms JinagaSpec.feed_forbidden\n#print axioms JinagaSpec.feed_unauthenticated\n#print axioms JinagaSpec.matchesNamed_erase\n#print axioms JinagaSpec.matches_erase\n#print axioms JinagaSpec.readFacts_forbidden\n#print axioms JinagaSpec.readFacts_unauthenticated\n#print axioms JinagaSpec.read_forbidden\n#print axioms JinagaSpec.read_unauthenticated\n#print axioms JinagaSpec.split_correct\n#print axioms JinagaSpec.isWellFormed_iff\n#print axioms JinagaSpec.store_correct\n#print axioms JinagaSpec.store_denies\n#print axioms JinagaSpec.maintain_correct\n#print axioms JinagaSpec.evaluate_perm\n#print axioms JinagaSpec.shakeTree_bound\n#print axioms JinagaSpec.candidates_complete\n#print axioms JinagaSpec.notify_correct\n#print axioms JinagaSpec.stream_correct\n#print axioms JinagaSpec.reorderOrSelf_correct\n#print axioms JinagaSpec.read_reduceGivenConditions\n#print axioms JinagaSpec.stream_correct_given\n#print axioms JinagaSpec.adds_sound\n#print axioms JinagaSpec.removes_sound\n#print axioms JinagaSpec.changes_complete\n#print axioms JinagaSpec.exact_correct\n#print axioms JinagaSpec.exact_stream_correct\n#print axioms JinagaSpec.Cascade.run_correct\n#print axioms JinagaSpec.Cascade.andThen_correct\n#print axioms JinagaSpec.Cascade.order_independent\n#print axioms JinagaSpec.Cascade.dropProperty_correct\n#print axioms JinagaSpec.Cascade.defineProperty_correct\n#print axioms JinagaSpec.Cascade.aggregate_correct\n#print axioms JinagaSpec.Cascade.min_denotation\n#print axioms JinagaSpec.Cascade.max_denotation\n#print axioms JinagaSpec.Cascade.average_denotation\n#print axioms JinagaSpec.Cascade.groupBy_correct\n#print axioms JinagaSpec.Cascade.filter_correct\n#print axioms JinagaSpec.Cascade.filter_denotation\n#print axioms JinagaSpec.Cascade.tiers_correct\n#print axioms JinagaSpec.Cascade.tiers_order_independent\n#print axioms JinagaSpec.Cascade.nodeKey_inj\n#print axioms JinagaSpec.Cascade.input_correct\n#print axioms JinagaSpec.Cascade.ops_correct\n#print axioms JinagaSpec.Cascade.ops_order_independent\n#print axioms JinagaSpec.Cascade.located\n#print axioms JinagaSpec.Cascade.session_apply\n#print axioms JinagaSpec.Cascade.inv_enqueue\n#print axioms JinagaSpec.Cascade.inv_flush\n#print axioms JinagaSpec.Cascade.record_before_push\n#print axioms JinagaSpec.Cascade.andThen_keeps\n#print axioms JinagaSpec.Cascade.ops_declared\n#print axioms JinagaSpec.Cascade.ops_heard\n#print axioms JinagaSpec.Cascade.tiers_keeps\n#print axioms JinagaSpec.Cascade.implements_run\n#print axioms JinagaSpec.Cascade.groupBy_implements\n#print axioms JinagaSpec.Cascade.aggregate_implements\n#print axioms JinagaSpec.Cascade.defineProperty_implements\n#print axioms JinagaSpec.Cascade.aggregate_cached_correct\n#print axioms JinagaSpec.Cascade.flatten_correct\n#print axioms JinagaSpec.Cascade.flatten_denotation\n#print axioms JinagaSpec.Cascade.flatten_keeps\n#print axioms JinagaSpec.Cascade.overlay_correct\n#print axioms JinagaSpec.Cascade.cumulativeSum_correct\n#print axioms JinagaSpec.Cascade.cumulativeSum_denotation\n#print axioms JinagaSpec.Cascade.cumulativeSum_val_sorted\n#print axioms JinagaSpec.Cascade.cumulativeSum_keeps\n#print axioms JinagaSpec.Cascade.replaceToDelta_correct\n#print axioms JinagaSpec.Cascade.replaceToDelta_denotation\n#print axioms JinagaSpec.Cascade.predecessor_sorted\n#print axioms JinagaSpec.Cascade.replaceToDelta_keeps\n#print axioms JinagaSpec.Cascade.pickBy_correct\n#print axioms JinagaSpec.Cascade.pickBy_denotation\n#print axioms JinagaSpec.Cascade.picked_sorted\n#print axioms JinagaSpec.Cascade.pickBy_keeps\n#print axioms JinagaSpec.Cascade.CMap.ext\n#print axioms JinagaSpec.Cascade.CMap.get_set\n#print axioms JinagaSpec.Cascade.Json.enc_inj\n#print axioms JinagaSpec.Cascade.lift_correct\n#print axioms JinagaSpec.Cascade.Join.after_correct\n#print axioms JinagaSpec.Cascade.Join.andThen_correct\n#print axioms JinagaSpec.Cascade.Join.order_independent\n#print axioms JinagaSpec.Cascade.enrich_correct\n#print axioms JinagaSpec.Cascade.enrich_denotation\n#print axioms JinagaSpec.Cascade.Encode.lt_total\n#print axioms JinagaSpec.Cascade.byOrder_strictTotal\n#print axioms JinagaSpec.Cascade.StrictTotal.swap\n#print axioms JinagaSpec.Cascade.within_correct\n#print axioms JinagaSpec.Cascade.within_denotation\n#print axioms JinagaSpec.Cascade.groupBy_within_correct\n#print axioms JinagaSpec.Cascade.filter_within_correct\n#print axioms JinagaSpec.Cascade.flatten_within_correct\n#print axioms JinagaSpec.buildFeeds_feedShape\n#print axioms JinagaSpec.feed_antitone\n#print axioms JinagaSpec.feeds_defer\n#print axioms JinagaSpec.caught_start\n#print axioms JinagaSpec.caught_page\n#print axioms JinagaSpec.caught_grow\n#print axioms JinagaSpec.caught_sync\n#print axioms JinagaSpec.feed_grow\n#print axioms JinagaSpec.buildFeeds_nodup\n#print axioms JinagaSpec.feeds_cover\n#print axioms JinagaSpec.feed_converges\n#print axioms JinagaSpec.flatFeeds_cover\n#print axioms JinagaSpec.mem_buildFeeds\n#print axioms JinagaSpec.reads_congr\n#print axioms JinagaSpec.readsAt_congr\n#print axioms JinagaSpec.readsAt_resultsAt\n#print axioms JinagaSpec.reads_of_mem_readsOf\n#print axioms JinagaSpec.reads_of_solution\n#print axioms JinagaSpec.setEq_resultsAt\n#print axioms JinagaSpec.reads_iff_readsOf\n#print axioms JinagaSpec.twoDeep_wellFormed\n#print axioms JinagaSpec.twoDeep_reads\n#print axioms JinagaSpec.isWellFormedDeep_iff\n#print axioms JinagaSpec.exact_deferral_impossible\n#print axioms JinagaSpec.contested_feasible\n#print axioms JinagaSpec.buildFeeds_consistent\n#print axioms JinagaSpec.buildFeeds_appendOnly\n#print axioms JinagaSpec.tuples_rename\n#print axioms JinagaSpec.read_integrity\n#print axioms JinagaSpec.stored_authorized\n#print axioms JinagaSpec.read_isolated\n#print axioms JinagaSpec.read_noninterference\n#print axioms JinagaSpec.write_noninterference\n#print axioms JinagaSpec.read_admitted\n#print axioms JinagaSpec.write_accepted\n#print axioms JinagaSpec.write_tooLarge\n#print axioms JinagaSpec.yields_iff\n#print axioms JinagaSpec.isConnectedDeep_iff\n#print axioms JinagaSpec.isConnected_asFeed\n#print axioms JinagaSpec.yields_iff_reads\n#print axioms JinagaSpec.Projection.names_iff_reads\n#print axioms JinagaSpec.confirms_eq_yields\n#print axioms JinagaSpec.Rule.covers_sound\n#print axioms JinagaSpec.Rule.covers_shares\n#print axioms JinagaSpec.Specification.bindsResult_iff\n#print axioms JinagaSpec.evalMatches_pinUnknown\n#print axioms JinagaSpec.Proof.bound_iff\n#print axioms JinagaSpec.read_badRequest\n#print axioms JinagaSpec.Replicator.read_bound\n#print axioms JinagaSpec.isFresh_iff\n#print axioms JinagaSpec.admits_stable\n#print axioms JinagaSpec.cache_valid\n#print axioms JinagaSpec.cached_read\n#print axioms JinagaSpec.Replicator.save_fresh\n#print axioms JinagaSpec.Replicator.run_closed\n#print axioms JinagaSpec.isClosed_iff\n#print axioms JinagaSpec.Closed.fresh_new\n#print axioms JinagaSpec.held_authorized\n#print axioms JinagaSpec.held_live\n#print axioms JinagaSpec.held_not_forbidden\n#print axioms JinagaSpec.held_noninterference\n#print axioms JinagaSpec.held_expires\n#print axioms JinagaSpec.wake_on_invalidates\n#print axioms JinagaSpec.denied_final\n#print axioms JinagaSpec.Holding.run_valid\n#print axioms JinagaSpec.withDistinctLabels_wellFormed\n#print axioms JinagaSpec.withDistinctLabels_descendants_wellFormed\n#print axioms JinagaSpec.withDistinctLabels_distinct\n#print axioms JinagaSpec.withDistinctLabels_evaluate\n#print axioms JinagaSpec.withDistinctLabels_readsOf\n#print axioms JinagaSpec.withDistinctLabels_reads\n#print axioms JinagaSpec.withDistinctLabels_rooted\n#print axioms JinagaSpec.withDistinctLabels_eq_self\n#print axioms JinagaSpec.withDistinctLabels_eq_self_of_wellFormed\n#print axioms JinagaSpec.feeds_cover_renamed\n#print axioms JinagaSpec.feeds_defer_renamed\n#print axioms JinagaSpec.buildFeeds_nodup_renamed\n#print axioms JinagaSpec.inverses_distinct\n#print axioms JinagaSpec.split_distinct\n#print axioms JinagaSpec.reduceGivenConditions_distinct\n#print axioms JinagaSpec.freshName_fresh\n#print axioms JinagaSpec.feed_converges_renamed\n#print axioms JinagaSpec.buildFeeds_consistent_renamed\n#print axioms JinagaSpec.buildFeeds_appendOnly_renamed\n#print axioms JinagaSpec.readFacts_authorized\n#print axioms JinagaSpec.readFacts_feedless\n#print axioms JinagaSpec.readFacts_final\n#print axioms JinagaSpec.readFacts_bound\n#print axioms JinagaSpec.projectsOutputs_sound\n#print axioms JinagaSpec.evalMatches_path\n#print axioms JinagaSpec.Graph.walk_ancestor\n#print axioms JinagaSpec.distributes_consistent\n#print axioms JinagaSpec.distributes_shares\n#print axioms JinagaSpec.Form.equiv_sat\n#print axioms JinagaSpec.level_ok\n#print axioms JinagaSpec.correspondences_sound\n#print axioms JinagaSpec.correspondences_refl\n#print axioms JinagaSpec.levelForm_closed\n#print axioms JinagaSpec.Rule.names_sound\n#print axioms JinagaSpec.covers_tupled\n#print axioms JinagaSpec.feed_relevant\n#print axioms JinagaSpec.load_served\n#print axioms JinagaSpec.serve_served\n#print axioms JinagaSpec.reads_relevant\n#print axioms JinagaSpec.feed_own\n#print axioms JinagaSpec.read_returned\n#print axioms JinagaSpec.admits_iff\n#print axioms JinagaSpec.admits_returned\n#print axioms JinagaSpec.keyProof_iff\n#print axioms JinagaSpec.Rule.names_iff\n#print axioms JinagaSpec.keyProof_sound\n#print axioms JinagaSpec.keyProof_complete\n#print axioms JinagaSpec.admits_names\n#print axioms JinagaSpec.Proof.yields_iff_exists\n#print axioms JinagaSpec.yields_stable\n#print axioms JinagaSpec.names_stable\n#print axioms JinagaSpec.cached_read_returned\n#print axioms JinagaSpec.content_equivalent\n#print axioms JinagaSpec.content_own\n#print axioms JinagaSpec.admits_erase\n#print axioms JinagaSpec.admits_rules_erase\n#print axioms JinagaSpec.reactive_erase\n#print axioms JinagaSpec.distributes_erase\n#print axioms JinagaSpec.feed_erase\n#print axioms JinagaSpec.read_erase\n#print axioms JinagaSpec.Specification.feeds_erase\n#print axioms JinagaSpec.Specification.descendants_erase\n#print axioms JinagaSpec.canonical_of_correspondences\n#print axioms JinagaSpec.read_objects_returned\n#print axioms JinagaSpec.cached_read_events\n#print axioms JinagaSpec.returns_indistinguishable\n#print axioms JinagaSpec.Specification.Binds.of_indistinguishable\n#print axioms JinagaSpec.feeds_local\n#print axioms JinagaSpec.flatFeeds_local\n#print axioms JinagaSpec.ancestorsOf_complete\n#print axioms JinagaSpec.covers_congr\n#print axioms JinagaSpec.distributes_congr\n#print axioms JinagaSpec.reactive_congr\n#print axioms JinagaSpec.reads_local\n#print axioms JinagaSpec.readFacts_local\n#print axioms JinagaSpec.admits_local\n#print axioms JinagaSpec.read_local\n#print axioms JinagaSpec.page_local\n#print axioms JinagaSpec.feed_local\n#print axioms JinagaSpec.load_local\n#print axioms JinagaSpec.withDistinctLabels_descendant\n#print axioms JinagaSpec.isRootedMatches_iff\n#print axioms JinagaSpec.Rule.mem_connectedWritings\n#print axioms JinagaSpec.Rule.mem_writingFeeds\n#print axioms JinagaSpec.Rule.writingFeeds_of_feeds\n#print axioms JinagaSpec.mem_of_mem_firstOfNormalForms\n#print axioms JinagaSpec.Rule.isConnectable_iff\n#print axioms JinagaSpec.Rule.Connectable.readsAs\n#print axioms JinagaSpec.exists_mem_zip\n#print axioms JinagaSpec.Specification.binds_readsAs\n#print axioms JinagaSpec.Specification.Binds.of_refl\n#print axioms JinagaSpec.Specification.writings_normalize\n#print axioms JinagaSpec.Rule.feeds_normalize\n#print axioms JinagaSpec.Rule.names_normalize\n#print axioms JinagaSpec.Rule.Names_normalize\n#print axioms JinagaSpec.Rule.assignments_normalize\n#print axioms JinagaSpec.Rule.covers_normalize\n#print axioms JinagaSpec.Rule.shares_normalize\n#print axioms JinagaSpec.Policy.tupled_rewrite\n#print axioms JinagaSpec.Policy.relevant_rewrite\n#print axioms JinagaSpec.Policy.distributes_rewrite\n#print axioms JinagaSpec.Policy.shares_rewrite\n#print axioms JinagaSpec.Rule.feeds_erase\n#print axioms JinagaSpec.binds_local\n#print axioms JinagaSpec.listKey_prefixFree\n#print axioms JinagaSpec.nameKey_prefixFree\n#print axioms JinagaSpec.append_prefixFree\n#print axioms JinagaSpec.labelKey_prefixFree\n#print axioms JinagaSpec.roleKey_prefixFree\n#print axioms JinagaSpec.pathKey_prefixFree\n#print axioms JinagaSpec.conditionKey_prefixFree\n#print axioms JinagaSpec.matchKey_prefixFree\n#print axioms JinagaSpec.matchesKey_prefixFree\n#print axioms JinagaSpec.conditionsKey_prefixFree\n#print axioms JinagaSpec.mergeSort_key_perm\n#print axioms JinagaSpec.sortMatches_perm\n#print axioms JinagaSpec.sortConditions_perm\n#print axioms JinagaSpec.normalizeEach_perm\n#print axioms JinagaSpec.normalizeConditions_perm\n#print axioms JinagaSpec.normalizeEach_reorders\n#print axioms JinagaSpec.normalizeConditions_reorders\n#print axioms JinagaSpec.normalizeProjection_reorders\n#print axioms JinagaSpec.normalizeComponents_reorders\n#print axioms JinagaSpec.Specification.normalize_reorders\n#print axioms JinagaSpec.Specification.sorted_reorders\n#print axioms JinagaSpec.projectionKey_prefixFree\n#print axioms JinagaSpec.componentKey_prefixFree\n#print axioms JinagaSpec.componentsKey_prefixFree\n#print axioms JinagaSpec.specKey_inj\n#print axioms JinagaSpec.Specification.labelsIn_relabel\n#print axioms JinagaSpec.Specification.relabel_relabel\n#print axioms JinagaSpec.Specification.relabel_reorders\n#print axioms JinagaSpec.Specification.labelsIn_reorders\n#print axioms JinagaSpec.Specification.reorders_sorted\n#print axioms JinagaSpec.Specification.sorted_relabel_congr\n#print axioms JinagaSpec.Specification.unknowns_relabel\n#print axioms JinagaSpec.Specification.named_relabel\n#print axioms JinagaSpec.Specification.normalize_sorted\n#print axioms JinagaSpec.mem_of_mem_firstOfSorted\n#print axioms JinagaSpec.Specification.rewrites_normalize\n#print axioms JinagaSpec.Specification.canonicalName_legal\n#print axioms JinagaSpec.unknownPrefix_not_prefix\n#print axioms JinagaSpec.mem_iff_indexIn\n#print axioms JinagaSpec.getElem?_indexIn\n#print axioms JinagaSpec.le_foldl_max\n#print axioms JinagaSpec.minByKey_spec\n#print axioms JinagaSpec.Chosen.map\n#print axioms JinagaSpec.Chosen.unmap\n#print axioms JinagaSpec.Chosen.exists\n#print axioms JinagaSpec.search_spec\n#print axioms JinagaSpec.tracePre_prune\n#print axioms JinagaSpec.fullKey_key\n#print axioms JinagaSpec.CGraph.Renamed.invariant\n#print axioms JinagaSpec.Specification.fullKey_corr\n#print axioms JinagaSpec.mergeSort_inj_perm\n#print axioms JinagaSpec.canonicalLeaf_least\n#print axioms JinagaSpec.search_found\n#print axioms JinagaSpec.canonicalLeaf_found\n#print axioms JinagaSpec.fullKey_split\n#print axioms JinagaSpec.listKey_split\n#print axioms JinagaSpec.canonKey_split\n#print axioms JinagaSpec.levelKey_split\n#print axioms JinagaSpec.Form.equiv_congr\n#print axioms JinagaSpec.Form.closed_congr\n#print axioms JinagaSpec.aligned_mem_bijections\n#print axioms JinagaSpec.aligned_of_equiv\n#print axioms JinagaSpec.canon_sound\n#print axioms JinagaSpec.Specification.form_wf\n#print axioms JinagaSpec.canonKey_sound\n#print axioms JinagaSpec.Form.canon_least\n#print axioms JinagaSpec.extendBy_spec\n#print axioms JinagaSpec.Form.Corr.graph\n#print axioms JinagaSpec.Form.Corr.leafKey\n#print axioms JinagaSpec.Form.autPrunes\n#print axioms JinagaSpec.canon_complete\n#print axioms JinagaSpec.leaf_sound\n#print axioms JinagaSpec.Form.key_sound\n#print axioms JinagaSpec.Form.key_complete\n#print axioms JinagaSpec.Form.key_iff\n#print axioms JinagaSpec.bijections_zip\n#print axioms JinagaSpec.canonKey_complete\n#print axioms JinagaSpec.canonKey_iff\n#print axioms JinagaSpec.mem_correspondences\n#print axioms JinagaSpec.correspondences_eq_search\n#print axioms JinagaSpec.correspondence_key\n#print axioms JinagaSpec.mem_correspondences_search\n#print axioms JinagaSpec.firstLeaf_chosen\n#print axioms JinagaSpec.Chosen.shape\n#print axioms JinagaSpec.CGraph.Renamed.colours\n#print axioms JinagaSpec.targetCell_map\n#print axioms JinagaSpec.Specification.edges_relabel\n#print axioms JinagaSpec.Specification.edges_reorders\n#print axioms JinagaSpec.Specification.edges_ends\n#print axioms JinagaSpec.Specification.relabel_of_id\n#print axioms JinagaSpec.Specification.same_of_sorted\n#print axioms JinagaSpec.Specification.named_of_sorted\n#print axioms JinagaSpec.Specification.graph_renamed\n#print axioms JinagaSpec.Specification.cell_corr\n#print axioms JinagaSpec.Specification.named_corr\n#print axioms JinagaSpec.Specification.symmetry_of_named\n#print axioms JinagaSpec.Specification.autPrunes\n#print axioms JinagaSpec.Specification.leastNamed_spec\n#print axioms JinagaSpec.Specification.leastNamed_corr\n#print axioms JinagaSpec.Specification.erase_reorders\n#print axioms JinagaSpec.Specification.normalize_relabel\n#print axioms JinagaSpec.Specification.normalize_rewrites\n#print axioms JinagaSpec.Specification.normalize_eq_iff\n#print axioms JinagaSpec.Specification.isLegalRenaming_iff\n#print axioms JinagaSpec.Specification.normalize_given\n#print axioms JinagaSpec.Rule.feeds_rewrites\n#print axioms JinagaSpec.Rule.writingFeeds_normalize\n#print axioms JinagaSpec.Rule.check_eq_none\n#print axioms JinagaSpec.Policy.isValid_iff\n#print axioms JinagaSpec.Policy.check_eq_none\n#print axioms JinagaSpec.Policy.check_some\n#print axioms JinagaSpec.Policy.connectable_of_isValid\n#print axioms JinagaSpec.isRootedDeep_iff\n#print axioms JinagaSpec.Replicator.read_perm\n#print axioms JinagaSpec.Replicator.readFacts_perm\n#print axioms JinagaSpec.Replicator.feed_perm\n#print axioms JinagaSpec.Replicator.load_perm\n#print axioms JinagaSpec.serve_tupled\n#print axioms JinagaSpec.refresh_tupled\n#print axioms JinagaSpec.Rule.userBound_iff\n#print axioms JinagaSpec.Rule.userProof_bound\n#print axioms JinagaSpec.isIdsUnique_iff\n#print axioms JinagaSpec.Graph.IdsUnique.append\n#print axioms JinagaSpec.Replicator.run_idsUnique\n#print axioms JinagaSpec.load_local_of_tupled\n#print axioms JinagaSpec.candidates_evaluate\n#print axioms JinagaSpec.isWellFormed_tupleSpec\n#print axioms JinagaSpec.tuples_stable\n#print axioms JinagaSpec.covers_stable\n#print axioms JinagaSpec.feed_wakes\n#print axioms JinagaSpec.stream_served\n#print axioms JinagaSpec.stream_relevant\n#print axioms JinagaSpec.stream_sends\n#print axioms JinagaSpec.stream_current\n#print axioms JinagaSpec.planOrder_mem\n#print axioms JinagaSpec.writeLevel_mem\n#print axioms JinagaSpec.writeMatches_mem\n#print axioms JinagaSpec.writeConditions_mem\n#print axioms JinagaSpec.writeExistentials_mem\n#print axioms JinagaSpec.writeProjection_mem\n#print axioms JinagaSpec.writeComponents_mem\n#print axioms JinagaSpec.writeSpec_mem\n#print axioms JinagaSpec.isBijection_iff\n#print axioms JinagaSpec.correspondences_of_correspondsUnder\n#print axioms JinagaSpec.isSearchFragment_iff\n#print axioms JinagaSpec.levelForm_noEq\n#print axioms JinagaSpec.mem_levelFeeds\n#print axioms JinagaSpec.writing_flat\n#print axioms JinagaSpec.writeLevel_cut\n#print axioms JinagaSpec.writeConditions_cut\n#print axioms JinagaSpec.embedNodes_complete\n#print axioms JinagaSpec.flatSearch_found\n#print axioms JinagaSpec.mem_feeds_of_writing\n#print axioms JinagaSpec.correspondsUnder_of_covers\n#print axioms JinagaSpec.top_mem_sites\n#print axioms JinagaSpec.touched_iff\n#print axioms JinagaSpec.sites_nodup\n#print axioms JinagaSpec.sites_inj\n#print axioms JinagaSpec.sites_given\n#print axioms JinagaSpec.fragment_same\n#print axioms JinagaSpec.writing_to\n#print axioms JinagaSpec.writing_from\n#print axioms JinagaSpec.flatAt_of_alike\n#print axioms JinagaSpec.writing_flatAt\n#print axioms JinagaSpec.walked_alike\n#print axioms JinagaSpec.isFlat_declares\n#print axioms JinagaSpec.mem_map_append_pair\n#print axioms JinagaSpec.flatSearch_stop\n#print axioms JinagaSpec.flatSearch_complete\n#print axioms JinagaSpec.flatCorresponds_iff\n#print axioms JinagaSpec.Rule.correspondencesOf_eq\n#print axioms JinagaSpec.Rule.mem_correspondencesOf\n#print axioms JinagaSpec.Rule.searchCovers_iff\n#print axioms JinagaSpec.Rule.searchShares_iff\n#print axioms JinagaSpec.Rule.searchShares_sound\n#print axioms JinagaSpec.searchCovers_tupled\n#print axioms JinagaSpec.Rule.correspondencesOf_normalize\n#print axioms JinagaSpec.Rule.searchCovers_normalize\n#print axioms JinagaSpec.Policy.searchDistributes_rewrite\n#print axioms JinagaSpec.Pointwise.getElem?\n#print axioms JinagaSpec.Pointwise.filterMap_getElem?\n#print axioms JinagaSpec.Pointwise.filter\n#print axioms JinagaSpec.mem_choices\n#print axioms JinagaSpec.filter_mem_splits\n#print axioms JinagaSpec.erase_mem_picks\n#print axioms JinagaSpec.matchWritings_eq\n#print axioms JinagaSpec.tupled_of_corresponds\n' > "$tmp/a.lean"
lake env lean "$tmp/a.lean" | tee "$tmp/out.txt"
if grep -q sorryAx "$tmp/out.txt"; then echo "one of the checked theorems depends on sorry"; exit 1; fi

echo "== Vectors are up to date"
lake build vectors
tmp="$(mktemp -d)"; lake exe vectors "$tmp" | grep "mutant"
for kind in split well-formed inverse cascade feeds content distinct-labels fact-read normal-form feed-stream membership; do
  diff -r "$tmp/$kind" "vectors/$kind" || { echo "vectors/$kind is out of date: run lake exe vectors"; exit 1; }
done
echo "vectors match the oracle"

echo "== Every mutant is caught by a named vector"
# The randomized checks of proved statements are scripts/audit.sh's: a random
# sample of the same definitions adds no evidence on each commit
# (jinaga-spec#106). What stays here is that each mutant of the split, the
# inverses, the feeds, the normal form and membership is caught by a named vector;
# `lake exe vectors` above does the same for the content, fact read, stream,
# cascade and connectivity mutants.
lake build check check-inverse check-feeds
.lake/build/bin/check mutants | grep -E "^[0-9]+ of|FAIL"
.lake/build/bin/check-inverse mutants | grep -E "^[0-9]+ of|FAIL"
.lake/build/bin/check-feeds mutants | grep -E "^[0-9]+ of|FAIL"

echo "== Randomized check of claims no theorem proves"
# A randomized check stays here only while its claim is checked and not
# proved, at a size that keeps this run short; remove it when the claim is
# proved. `check-feeds claims` writes each random specification of at most
# `maxWritten` matches as a rule and checks, of its feeds (jinaga-spec#104,
# jinaga-spec#101; docs/findings.md, "Not proved"):
#   - the cut orders lose no feed, and the deduplication none: every feed of
#     every connected writing in every order is one with a rule feed;
#   - T7 for rule feeds: a rule rooted and joined as written keeps a feed
#     equivalent to each of its own;
#   - `Specification.writingBound` bounds the writings;
#   - the Hamiltonian reduction (jinaga-spec#116): the rule `hamRule G`
#     shares the path's feed exactly when `G` has a Hamiltonian path.
# (That comparing canonical keys finds the correspondences trying every
# bijection of the nodes finds was checked here until jinaga-spec#114 proved
# it: `correspondences_eq_search`.) The membership search's agreement with
# the definition is proved (`Rule.correspondencesOf_eq`); how often it needs
# the definition is measured below (`check-feeds membership-coverage`), not
# bounded.
claims="$(mktemp -d)"
.lake/build/bin/check-feeds claims 1 > "$claims/1" 2>&1 & one=$!
.lake/build/bin/check-feeds claims 2 > "$claims/2" 2>&1 & two=$!
failed=""
wait "$one" || failed=1
wait "$two" || failed=1
cat "$claims/1" "$claims/2"
[ -z "$failed" ]

echo "== How often the membership search needs the definition (measured, not proved)"
# On 300 random rules per seed, in the fragment: correspondences the search
# finds, those it leaves to the definition, and those it refuses. About 4 s each.
.lake/build/bin/check-feeds membership-coverage 1
.lake/build/bin/check-feeds membership-coverage 2

# Absolute, since the steps below run from ports/typescript.
jinaga="${JINAGA_JS:-../jinaga.js}"
case "$jinaga" in /*) ;; *) jinaga="$PWD/$jinaga" ;; esac
if [ -d "$jinaga" ]; then jinaga="$(cd "$jinaga" && pwd)"; fi

echo "== Content, fact read and stream vectors against the TypeScript reference store"
(
  cd ports/typescript
  npm ci --silent
  npm run --silent content | grep -E "content vectors pass|FAIL"
  npm run --silent fact-read | grep -E "fact read vectors pass|fact read mutants|FAIL"
  npm run --silent feed-stream | grep -E "stream vectors pass|stream mutants|FAIL"
  npm run --silent normal-form | grep -E "normal form vectors pass|normal form mutants|FAIL"
  npm run --silent membership | grep -E "membership vectors pass|membership fragment mutants|FAIL"
  # Checked against jinaga.js's hashing primitives too, when $jinaga is a checkout.
  JINAGA_JS="$jinaga" npm run --silent content-hash | grep -E "content-hash vectors pass|FAIL"
)

if [ -d "$jinaga/src/specification" ]; then
  echo "== TypeScript port against $jinaga"
  # Each step is its own statement, not chained with && or ;: under set -e, a
  # failure partway through an && list (e.g. cd or npm ci) does not stop the
  # script, and a later, unrelated command succeeding can mask it.
  (
    cd ports/typescript
    npm ci --silent
    JINAGA_JS="$jinaga" npm run --silent vectors | grep -E "vectors pass|vectors agree|FAIL"
    dump="$(mktemp -d)/inverse-dump.json"
    (cd ../.. && lake exe check-inverse dump "$dump" 1 > /dev/null)
    JINAGA_JS="$jinaga" npx tsx inverse-diff.ts "$dump" | grep -E "specifications|FAIL"
    JINAGA_JS="$jinaga" npm run --silent inverse | grep -E "inverse vectors|FAIL|misses changes"
    # The reference TypeScript implementation, against the vectors and against
    # the Lean definition on random specifications.
    JINAGA_JS="$jinaga" PORT=./inverse-candidates.ts npm run --silent inverse | grep -E "inverse vectors|FAIL"
    cands="$(mktemp -d)/candidates-dump.json"
    (cd ../.. && lake exe check-inverse dump-candidates "$cands" 1 > /dev/null)
    npx tsx reference-diff.ts "$cands" | grep -E "specifications|FAIL"
    # The feed vectors: the reference implementation must pass them; jinaga.js's
    # buildFeeds is reported, and must miss a result only where the runner says.
    JINAGA_JS="$jinaga" PORT=./feed-builder.ts npm run --silent feeds | grep -E "feed vectors|FAIL"
    JINAGA_JS="$jinaga" npm run --silent feeds | grep -E "feed vectors|FAIL|expected"
    JINAGA_JS="$jinaga" npm run --silent audit | tail -2
  )
else
  echo "== TypeScript port skipped (no jinaga.js checkout at $jinaga)"
fi

cascade="${CASCADE_CORE:-../jinaga-cascade-core}"
if [ -d "$cascade/src/steps" ]; then
  cascade="$(cd "$cascade" && pwd)"
  echo "== Cascade vectors against $cascade"
  (
    cd ports/typescript
    npm ci --silent
    CASCADE_CORE="$cascade" npm run --silent cascade 2>/dev/null | grep -E "cascade vector runs|FAIL"
  )
else
  echo "== Cascade vectors skipped (no jinaga-cascade-core checkout at $cascade)"
fi
echo "OK"
