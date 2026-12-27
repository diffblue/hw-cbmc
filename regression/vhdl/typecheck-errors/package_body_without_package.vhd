-- IEEE 1076-2008 4.8: "the simple name at the start of a package body
-- shall repeat the package identifier" of a package declaration in the
-- same library; there is no package nopkg.
package body nopkg is -- illegal: no package nopkg
end;
entity package_body_without_package is
end;
architecture rtl of package_body_without_package is
begin
end;
