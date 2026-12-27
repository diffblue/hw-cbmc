-- IEEE 1076-2008 4.7: "If a simple name appears at the end of the
-- package declaration, it shall repeat the identifier of the package
-- declaration."
package pk is
end wrong; -- illegal: does not repeat pk
entity end_name_package is
end;
architecture rtl of end_name_package is
begin
end;
