-- IEEE 1076-2008 4.8: the simple name after "end package body" shall
-- repeat the identifier of the package body
package end_name_package_body1_pkg is
  function f(a : bit) return bit;
end package end_name_package_body1_pkg;
package body end_name_package_body1_pkg is
  function f(a : bit) return bit is
  begin return a; end;
end package body pkg;
entity end_name_package_body1 is end;
architecture rtl of end_name_package_body1 is begin end;
