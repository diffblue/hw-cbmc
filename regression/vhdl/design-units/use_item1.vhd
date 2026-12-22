-- IEEE 1076-2008 12.4: "use work.pk.t" makes only t of package pk
-- potentially visible; a second use clause names the constant k.
package pk is
  type t is (a, b);
  constant k : integer := 1;
  constant hidden : integer := 2;
end;
use work.pk.t;
use work.pk.k;
entity use_item1 is
  port(o : out integer);
end;
architecture rtl of use_item1 is
  signal s : t := a;
begin
  o <= k;
  p1: assert s = a;
end;
