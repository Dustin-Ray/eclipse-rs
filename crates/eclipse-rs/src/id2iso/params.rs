//! The `E0` endomorphism actions of the three SQIsign round-3 levels, from
//! the generated constants.

use super::E0Actions;
use crate::precomp;

/// Level I: `p324_3`.
pub fn level1() -> E0Actions<{ precomp::p324_3::IBZ_NLIMBS }> {
    use precomp::p324_3 as c;
    E0Actions::from_bytes(
        &c::ACTION_I,
        &c::ACTION_J,
        &c::ACTION_GEN2,
        &c::ACTION_GEN3,
        &c::ACTION_GEN4,
    )
}

/// Level III: `p500_27`.
pub fn level3() -> E0Actions<{ precomp::p500_27::IBZ_NLIMBS }> {
    use precomp::p500_27 as c;
    E0Actions::from_bytes(
        &c::ACTION_I,
        &c::ACTION_J,
        &c::ACTION_GEN2,
        &c::ACTION_GEN3,
        &c::ACTION_GEN4,
    )
}

/// Level V: `p664_17`.
pub fn level5() -> E0Actions<{ precomp::p664_17::IBZ_NLIMBS }> {
    use precomp::p664_17 as c;
    E0Actions::from_bytes(
        &c::ACTION_I,
        &c::ACTION_J,
        &c::ACTION_GEN2,
        &c::ACTION_GEN3,
        &c::ACTION_GEN4,
    )
}

/// Round-2 level I: `p248_5`.
#[cfg(feature = "round2")]
pub fn level1_round2() -> E0Actions<{ precomp::p248_5::IBZ_NLIMBS }> {
    use precomp::p248_5 as c;
    E0Actions::from_bytes(
        &c::ACTION_I,
        &c::ACTION_J,
        &c::ACTION_GEN2,
        &c::ACTION_GEN3,
        &c::ACTION_GEN4,
    )
}

/// Round-2 level III: `p376_65`.
#[cfg(feature = "round2")]
pub fn level3_round2() -> E0Actions<{ precomp::p376_65::IBZ_NLIMBS }> {
    use precomp::p376_65 as c;
    E0Actions::from_bytes(
        &c::ACTION_I,
        &c::ACTION_J,
        &c::ACTION_GEN2,
        &c::ACTION_GEN3,
        &c::ACTION_GEN4,
    )
}

/// MIKE's rigorous level-I prime `p374_117`.
pub fn mike_rigorous_l1() -> E0Actions<{ precomp::p374_117::IBZ_NLIMBS }> {
    use precomp::p374_117 as c;
    E0Actions::from_bytes(
        &c::ACTION_I,
        &c::ACTION_J,
        &c::ACTION_GEN2,
        &c::ACTION_GEN3,
        &c::ACTION_GEN4,
    )
}

/// Round-2 level V: `p500_27`, the same actions as round-3 level III.
#[cfg(feature = "round2")]
pub fn level5_round2() -> E0Actions<{ precomp::p500_27::IBZ_NLIMBS }> {
    level3()
}
