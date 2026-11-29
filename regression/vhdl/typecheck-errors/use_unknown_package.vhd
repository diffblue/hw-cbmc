-- IEEE 1076-2008 12.4: the selected name in a use clause shall denote
-- a library unit; library work has no package unknown.
use work.unknown.all; -- illegal: no such package
entity use_unknown_package is
end;
architecture rtl of use_unknown_package is
begin
end;
