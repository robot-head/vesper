import PlaceIRRoomExtract

namespace Vesper.PlaceIRRoomProof
set_option linter.unusedSimpArgs false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def roomMath (n : Nat) : Nat := n+n/8+65536

theorem add_route (a b : UInt64) : add a b=a+b := by
  simp [add,Id.run,pure]

theorem room_route (rows : UInt64) :
    with_room rows=(rows+rows/8)+65536 := by
  simp [with_room,Id.run,pure,add_route]

theorem room_rank (rows : UInt64) :
    (with_room rows).toNat=roomMath rows.toNat%18446744073709551616 := by
  rw [room_route,UInt64.toNat_add,UInt64.toNat_add,UInt64.toNat_div]
  change ((rows.toNat+rows.toNat/8)%18446744073709551616+65536)%18446744073709551616=_
  unfold roomMath
  omega

theorem math_safe_iff (n : Nat) :
    roomMath n<18446744073709551616 ↔ n≤16397105843297320959 := by
  unfold roomMath
  omega

theorem math_bounded (n : Nat) (h:n<18446744073709551616) :
    roomMath n<2*18446744073709551616 := by
  unfold roomMath
  omega

theorem room_nowrap (rows : UInt64) (h:rows.toNat≤16397105843297320959) :
    (with_room rows).toNat=roomMath rows.toNat := by
  rw [room_rank,Nat.mod_eq_of_lt ((math_safe_iff _).mpr h)]

theorem room_overflow_once (rows : UInt64) (h:16397105843297320959<rows.toNat) :
    (with_room rows).toNat=roomMath rows.toNat-18446744073709551616 := by
  have hl:18446744073709551616≤roomMath rows.toNat := by
    have he:=math_safe_iff rows.toNat
    omega
  have hu:=math_bounded rows.toNat rows.toNat_lt
  rw [room_rank]
  omega

theorem room_safe_grows (rows : UInt64) (h:rows.toNat≤16397105843297320959) :
    rows.toNat<(with_room rows).toNat := by
  rw [room_nowrap rows h]
  unfold roomMath
  omega

theorem room_unsafe_shrinks (rows : UInt64) (h:16397105843297320959<rows.toNat) :
    (with_room rows).toNat<rows.toNat := by
  have hb:=rows.toNat_lt
  rw [room_overflow_once rows h]
  unfold roomMath
  omega

theorem room_growth_iff (rows : UInt64) :
    rows.toNat<(with_room rows).toNat ↔ rows.toNat≤16397105843297320959 := by
  constructor
  · intro h
    by_cases hn:rows.toNat≤16397105843297320959
    · exact hn
    · have hbad:=room_unsafe_shrinks rows (by omega)
      omega
  · exact room_safe_grows rows

theorem spare_exact (rows : UInt64) (h:rows.toNat≤16397105843297320959) :
    (with_room rows).toNat-rows.toNat=rows.toNat/8+65536 := by
  rw [room_nowrap rows h]
  unfold roomMath
  omega

theorem spare_bounds (rows : UInt64) (h:rows.toNat≤16397105843297320959) :
    65536≤(with_room rows).toNat-rows.toNat ∧
      8*((with_room rows).toNat-rows.toNat-65536)≤rows.toNat ∧
      rows.toNat<8*((with_room rows).toNat-rows.toNat-65536)+8 := by
  rw [spare_exact rows h]
  omega

theorem monotone_safe (a b : UInt64) (h:a.toNat<b.toNat) (hb:b.toNat≤16397105843297320959) :
    (with_room a).toNat<(with_room b).toNat := by
  rw [room_nowrap a (by omega),room_nowrap b hb]
  unfold roomMath
  omega

theorem step_safe (rows : UInt64) (h:rows.toNat<16397105843297320959) :
    (with_room (rows+1)).toNat-(with_room rows).toNat=
      if rows.toNat%8=7 then 2 else 1 := by
  have he:(rows+1).toNat=rows.toNat+1 := by
    rw [UInt64.toNat_add]
    change (rows.toNat+1)%18446744073709551616=rows.toNat+1
    exact Nat.mod_eq_of_lt (by omega)
  rw [room_nowrap (rows+1) (by omega),room_nowrap rows (by omega),he]
  unfold roomMath
  split <;> omega

theorem max_safe_boundary :
    with_room 16397105843297320959=18446744073709551614 := by decide

theorem first_wrap_boundary :
    with_room 16397105843297320960=0 := by decide

theorem empty_room : with_room 0=65536 := by decide

theorem max_input_rank :
    with_room 18446744073709551615=2305843009213759486 := by decide

-- Actual emitted exact-read headroom controls
example : with_room 0=65536 := by decide
example : (with_room 1).toNat-(with_room 0).toNat=1 := by decide
example : with_room 1=65537 := by decide
example : (with_room 2).toNat-(with_room 1).toNat=1 := by decide
example : with_room 2=65538 := by decide
example : (with_room 3).toNat-(with_room 2).toNat=1 := by decide
example : with_room 6=65542 := by decide
example : (with_room 7).toNat-(with_room 6).toNat=1 := by decide
example : with_room 7=65543 := by decide
example : (with_room 8).toNat-(with_room 7).toNat=2 := by decide
example : with_room 8=65545 := by decide
example : (with_room 9).toNat-(with_room 8).toNat=1 := by decide
example : with_room 9=65546 := by decide
example : (with_room 10).toNat-(with_room 9).toNat=1 := by decide
example : with_room 15=65552 := by decide
example : (with_room 16).toNat-(with_room 15).toNat=2 := by decide
example : with_room 16=65554 := by decide
example : (with_room 17).toNat-(with_room 16).toNat=1 := by decide
example : with_room 17=65555 := by decide
example : (with_room 18).toNat-(with_room 17).toNat=1 := by decide
example : with_room 65534=139261 := by decide
example : (with_room 65535).toNat-(with_room 65534).toNat=1 := by decide
example : with_room 65535=139262 := by decide
example : (with_room 65536).toNat-(with_room 65535).toNat=2 := by decide
example : with_room 65536=139264 := by decide
example : (with_room 65537).toNat-(with_room 65536).toNat=1 := by decide
example : with_room 65537=139265 := by decide
example : (with_room 65538).toNat-(with_room 65537).toNat=1 := by decide
example : with_room 4294967295=4831903742 := by decide
example : (with_room 4294967296).toNat-(with_room 4294967295).toNat=2 := by decide
example : with_room 4294967296=4831903744 := by decide
example : (with_room 4294967297).toNat-(with_room 4294967296).toNat=1 := by decide
example : with_room 4294967297=4831903745 := by decide
example : (with_room 4294967298).toNat-(with_room 4294967297).toNat=1 := by decide
example : with_room 9223372036854775807=10376293541461688318 := by decide
example : (with_room 9223372036854775808).toNat-(with_room 9223372036854775807).toNat=2 := by decide
example : with_room 9223372036854775808=10376293541461688320 := by decide
example : (with_room 9223372036854775809).toNat-(with_room 9223372036854775808).toNat=1 := by decide
example : with_room 9223372036854775809=10376293541461688321 := by decide
example : (with_room 9223372036854775810).toNat-(with_room 9223372036854775809).toNat=1 := by decide
example : with_room 18446744073709551615=2305843009213759486 := by decide
example : with_room 18446744073709551614=2305843009213759485 := by decide
example : with_room 16397105843297320943=18446744073709551596 := by decide
example : (with_room 16397105843297320944).toNat-(with_room 16397105843297320943).toNat=2 := by decide
example : with_room 16397105843297320944=18446744073709551598 := by decide
example : (with_room 16397105843297320945).toNat-(with_room 16397105843297320944).toNat=1 := by decide
example : with_room 16397105843297320945=18446744073709551599 := by decide
example : (with_room 16397105843297320946).toNat-(with_room 16397105843297320945).toNat=1 := by decide
example : with_room 16397105843297320946=18446744073709551600 := by decide
example : (with_room 16397105843297320947).toNat-(with_room 16397105843297320946).toNat=1 := by decide
example : with_room 16397105843297320947=18446744073709551601 := by decide
example : (with_room 16397105843297320948).toNat-(with_room 16397105843297320947).toNat=1 := by decide
example : with_room 16397105843297320948=18446744073709551602 := by decide
example : (with_room 16397105843297320949).toNat-(with_room 16397105843297320948).toNat=1 := by decide
example : with_room 16397105843297320949=18446744073709551603 := by decide
example : (with_room 16397105843297320950).toNat-(with_room 16397105843297320949).toNat=1 := by decide
example : with_room 16397105843297320950=18446744073709551604 := by decide
example : (with_room 16397105843297320951).toNat-(with_room 16397105843297320950).toNat=1 := by decide
example : with_room 16397105843297320951=18446744073709551605 := by decide
example : (with_room 16397105843297320952).toNat-(with_room 16397105843297320951).toNat=2 := by decide
example : with_room 16397105843297320952=18446744073709551607 := by decide
example : (with_room 16397105843297320953).toNat-(with_room 16397105843297320952).toNat=1 := by decide
example : with_room 16397105843297320953=18446744073709551608 := by decide
example : (with_room 16397105843297320954).toNat-(with_room 16397105843297320953).toNat=1 := by decide
example : with_room 16397105843297320954=18446744073709551609 := by decide
example : (with_room 16397105843297320955).toNat-(with_room 16397105843297320954).toNat=1 := by decide
example : with_room 16397105843297320955=18446744073709551610 := by decide
example : (with_room 16397105843297320956).toNat-(with_room 16397105843297320955).toNat=1 := by decide
example : with_room 16397105843297320956=18446744073709551611 := by decide
example : (with_room 16397105843297320957).toNat-(with_room 16397105843297320956).toNat=1 := by decide
example : with_room 16397105843297320957=18446744073709551612 := by decide
example : (with_room 16397105843297320958).toNat-(with_room 16397105843297320957).toNat=1 := by decide
example : with_room 16397105843297320958=18446744073709551613 := by decide
example : (with_room 16397105843297320959).toNat-(with_room 16397105843297320958).toNat=1 := by decide
example : with_room 16397105843297320959=18446744073709551614 := by decide
example : with_room 16397105843297320960=0 := by decide
example : with_room 16397105843297320961=1 := by decide
example : with_room 16397105843297320962=2 := by decide
example : with_room 16397105843297320963=3 := by decide
example : with_room 16397105843297320964=4 := by decide
example : with_room 16397105843297320965=5 := by decide
example : with_room 16397105843297320966=6 := by decide
example : with_room 16397105843297320967=7 := by decide
example : with_room 16397105843297320968=9 := by decide
example : with_room 16397105843297320969=10 := by decide
example : with_room 16397105843297320970=11 := by decide
example : with_room 16397105843297320971=12 := by decide
example : with_room 16397105843297320972=13 := by decide
example : with_room 16397105843297320973=14 := by decide
example : with_room 16397105843297320974=15 := by decide
example : with_room 16397105843297320975=16 := by decide
example : with_room 15860402102123842989=17842952364889388898 := by decide
example : with_room 7273575876580499574=8182772861153127556 := by decide
example : with_room 8865281517519135030=9973441707209092444 := by decide
example : with_room 3485510186621062260=3921198959948760578 := by decide
example : with_room 3236705911238380268=3641294150143243337 := by decide
example : with_room 10885233071271705465=12245887205180734184 := by decide
example : with_room 11156226912729756367=12550755276821041448 := by decide
example : with_room 15684481891198857450=17645042127598780167 := by decide
example : with_room 15972665364527374987=17969248535093362396 := by decide
example : with_room 10344392119048899982=11637441133930078015 := by decide
example : with_room 645269288288561941=725927949324697719 := by decide
example : with_room 3363491038161739523=3783927417932022499 := by decide
example : with_room 6177946897817735677=6950190260045018172 := by decide
example : with_room 1017748214402220190=1144966741202563249 := by decide
example : with_room 13340112794022449183=15007626893275320866 := by decide
example : with_room 14228648557578896383=16007229627276323966 := by decide
example : with_room 3836218302174783160=4315745589946696591 := by decide
example : with_room 11758576192419380597=13228398216471868707 := by decide
example : with_room 18182783979729537871=2008887903486244024 := by decide
example : with_room 10591109319140219417=11914997984032812380 := by decide
example : with_room 6073964772129268077=6833210368645492122 := by decide
example : with_room 13599634467830471407=15299588776309345868 := by decide
example : with_room 1088271138339594778=1224305030632109661 := by decide
example : with_room 9272385106312786398=10431433244601950233 := by decide
example : with_room 1017475978290269373=1144660475576618580 := by decide
example : with_room 939424833970273252=1056852938216622944 := by decide
example : with_room 15890586057494623763=17876909314681517269 := by decide
example : with_room 7856605151738947903=8838680795706381926 := by decide
example : with_room 3927660590810728493=4418618164662135090 := by decide
example : with_room 6598492726239266173=7423304317019239980 := by decide
example : with_room 7814147905420099895=8790916393597677917 := by decide
example : with_room 14751663867370731509=16595621850792138483 := by decide
example : with_room 11459324015945358170=12891739517938593477 := by decide
example : with_room 12734651306919198956=14326482720284164361 := by decide
example : with_room 14351648435862208493=16145604490345050090 := by decide
example : with_room 3887457160061030994=4373389305068725404 := by decide
example : with_room 8847197993900687350=9953097743138338804 := by decide
example : with_room 10248424865629175049=11529477973832887466 := by decide
example : with_room 6460021831952574899=7267524560946712297 := by decide
example : with_room 13820421352411938592=15547974021463496452 := by decide
example : with_room 3250722106254691934=3657062369536593961 := by decide
example : with_room 6280856739192765890=7065963831591927162 := by decide
example : with_room 3654971580302731961=4111843027840638992 := by decide
example : with_room 1704872531591826348=1917981598040870177 := by decide
example : with_room 921142989686494395=1036285863397371730 := by decide
example : with_room 13563253565098799058=15258660260736214476 := by decide
example : with_room 8002672326661151757=9003006367493861262 := by decide
example : with_room 16652751661386221173=287601545350012739 := by decide
example : with_room 7162778361497815737=8058125656685108240 := by decide
example : with_room 16390150994601761260=18438919868927046953 := by decide
example : with_room 6309176039145055071=7097823044038252490 := by decide
example : with_room 5690958037488623577=6402327792174767060 := by decide
example : with_room 17560489225368459814=1308806304830031210 := by decide
example : with_room 3331061681209950482=3747444391361259828 := by decide
example : with_room 13261367583362226960=14919038531282570866 := by decide
example : with_room 5053459964902965286=5685142460515901482 := by decide
example : with_room 9892075213324464038=11128584614990087578 := by decide
example : with_room 5348836663524117369=6017441246464697576 := by decide
example : with_room 13821590391035974831=15549289189915537220 := by decide
example : with_room 17080465546881487558=768779666532187422 := by decide
example : with_room 4326347003203253731=4867140378603725983 := by decide
example : with_room 6623710561994174408=7451674382243511745 := by decide
example : with_room 10397618421858289943=11697320724590641721 := by decide
example : with_room 5015574951205321541=5642521820106052269 := by decide
example : with_room 15632850922312117107=17586957287601197281 := by decide
example : with_room 8147213100591189477=9165614738165153697 := by decide
example : with_room 6069467722543144894=6828151187861103541 := by decide
example : with_room 12947768066575692801=14566239074897719937 := by decide
example : with_room 11036727385422042025=12416318308599862814 := by decide
example : with_room 7319771086515603918=8234742472330119943 := by decide
example : with_room 6269950952644565597=7053694821725201832 := by decide
example : with_room 17693352519934700969=1458277511217052510 := by decide
example : with_room 12121290231945811762=13636451510939103768 := by decide
example : with_room 5830679867676184092=6559514851135772639 := by decide
example : with_room 5605324949993812352=6305990568743104432 := by decide
example : with_room 5231492893918074467=5885429505657899311 := by decide
example : with_room 1591578775291003279=1790526122202444224 := by decide
example : with_room 14660564997522229580=16493135622212573813 := by decide
example : with_room 2410364264293791582=2711659797330581065 := by decide
example : with_room 2927869968072699184=3293853714081852118 := by decide
example : with_room 525849917905674986=591581157643949895 := by decide
example : with_room 13746226918342493999=15464505283135371284 := by decide
example : with_room 17941496585894151137=1737439585421433949 := by decide
example : with_room 3043930048197307942=3424421304222036970 := by decide
example : with_room 5739719343663253498=6457184261621225721 := by decide
example : with_room 7738866862646280309=8706225220477130883 := by decide
example : with_room 12742997632928340149=14335872337044448203 := by decide
example : with_room 17332144322219768132=1051918288787753068 := by decide
example : with_room 13029405519470642358=14658081209404538188 := by decide
example : with_room 9164934424659965631=10310551227742526870 := by decide
example : with_room 11159646358743437074=12554602153586432244 := by decide
example : with_room 13763630891337518860=15484084752754774253 := by decide
example : with_room 17931925562706740242=1726672184335596692 := by decide
example : with_room 4302637623941874458=4840467326934674301 := by decide
example : with_room 16264411678715303708=18297463138554782207 := by decide
example : with_room 10902059417428362418=12264816844606973256 := by decide
example : with_room 8684690219456553531=9770276496888688258 := by decide
example : with_room 8697710403323659327=9784924203739182278 := by decide
example : with_room 17732039801236999415=1501800702682138261 := by decide
example : with_room 12346925864255992494=13890291597288057091 := by decide
example : with_room 1188309771512366667=1336848492951478036 := by decide
example : with_room 12098236401137748231=13610515951280032295 := by decide
example : with_room 4821243773176094933=5423899244823172335 := by decide
example : with_room 8986880970975364820=10110241092347350958 := by decide
example : with_room 10643150878218787673=11973544737996201668 := by decide
example : with_room 1668629023092887855=1877207650979564372 := by decide
example : with_room 2120831953287433549=2385935947448428278 := by decide
example : with_room 11296949325286720407=12709067990947625993 := by decide
example : with_room 10657751597990895056=11989970547739822474 := by decide
example : with_room 4631971466614610795=5210967899941502680 := by decide
example : with_room 18163109012876574621=1986753565776660368 := by decide
example : with_room 3123704906767012002=3514168020112954038 := by decide
example : with_room 12852675525711594499=14459259966425609347 := by decide
example : with_room 5201511849756209099=5851700830975800772 := by decide
example : with_room 12257090957107385684=13789227326745874430 := by decide
example : with_room 13555548682443953150=15249992267749512829 := by decide
example : with_room 100219374060568665=112746795818205284 := by decide
example : with_room 2378928575479532057=2676294647414539100 := by decide
example : with_room 13428005377930075085=15106506050171400006 := by decide
example : with_room 5174563216250295738=5821383618281648241 := by decide
example : with_room 1112812326568736401=1251913867389893987 := by decide
example : with_room 2114394991218142908=2378694365120476307 := by decide
example : with_room 4464340873312655841=5022383482476803357 := by decide
example : with_room 11295829696524885010=12707808408590561172 := by decide
example : with_room 7548767599143453098=8492363549036450271 := by decide
example : with_room 11659077361221399081=13116462031374139502 := by decide
example : with_room 10740066369706726541=12082574665920132894 := by decide
example : with_room 4557153255466823140=5126797412400241568 := by decide
#print axioms add_route
#print axioms room_route
#print axioms room_rank
#print axioms math_safe_iff
#print axioms math_bounded
#print axioms room_nowrap
#print axioms room_overflow_once
#print axioms room_safe_grows
#print axioms room_unsafe_shrinks
#print axioms room_growth_iff
#print axioms spare_exact
#print axioms spare_bounds
#print axioms monotone_safe
#print axioms step_safe
#print axioms max_safe_boundary
#print axioms first_wrap_boundary
#print axioms empty_room
#print axioms max_input_rank
end Vesper.PlaceIRRoomProof
