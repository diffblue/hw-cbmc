-- IEEE 1076-2008 12.4: "use work.pk.t" makes only t potentially
-- visible; the constant k of the same package is not.
package pk is
  type t is (a, b);
  constant k : integer := 1;
end;
use work.pk.t;
entity use_single_item is
  port(o : out integer);
end;
architecture rtl of use_single_item is
  signal s : t;
begin
  o <= k; -- illegal: k is not visible
end;
