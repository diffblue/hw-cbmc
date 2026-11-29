-- IEEE 1076-2008 12.4: the suffix of a selected name in a use clause
-- shall denote a declaration in the package; pk has no x.
package pk is
  type t is (a, b);
end;
use work.pk.x; -- illegal: no such declaration
entity use_unknown_item is
end;
architecture rtl of use_unknown_item is
begin
end;
