-- IEEE 1076-2008 12.4: a declaration made potentially visible by a use
-- clause does not hide the name of a library: the type work of package
-- pk is visible, and work.pk.work still denotes it through the library.
-- "use work.pk" makes the package name visible (12.4).
package pk is
  type work is (foo, bar);
end;
use work.pk;
use work.pk.all;
entity library_name1 is
  port(o : out boolean);
end;
architecture rtl of library_name1 is
  signal d : work.pk.work := foo;
  signal e : work := bar;
begin
  o <= d = foo;
  p1: assert d /= e;
end;
