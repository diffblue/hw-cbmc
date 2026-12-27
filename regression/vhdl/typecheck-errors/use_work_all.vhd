-- IEEE 1076-2008 12.4: "use work.all" makes the library units of work
-- (the package pk) potentially visible, not their contents; t still
-- requires "use work.pk.all" or the selected name work.pk.t.
package pk is
  type t is (a, b);
end;
use work.all;
entity use_work_all is
end;
architecture rtl of use_work_all is
  signal s : t; -- illegal: only pk itself is visible
begin
end;
