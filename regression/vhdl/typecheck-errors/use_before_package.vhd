-- IEEE 1076-2008 13.1: design units are analysed in file order; the use
-- clause precedes the declaration of package pk.
use work.pk.all; -- illegal: pk is declared later
entity use_before_package is
end;
architecture rtl of use_before_package is
begin
end;
package pk is
  type t is (a, b);
end;
