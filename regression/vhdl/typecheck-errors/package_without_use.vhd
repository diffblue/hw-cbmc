-- IEEE 1076-2008 12.4: declarations in a package are made directly
-- visible only by a use clause (or by a selected name); without one, t
-- is not visible in the architecture.
package pk is
  type t is (a, b);
end;
entity package_without_use is
end;
architecture rtl of package_without_use is
  signal s : t; -- illegal: t is not visible without "use work.pk.all"
begin
end;
