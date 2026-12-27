-- IEEE 1076-2008 12.4: a use clause for ieee.numeric_std does not make
-- the declarations of ieee.std_logic_1164 visible; std_logic requires
-- its own use clause.
library ieee;
use ieee.numeric_std.all;
entity numeric_std_without_1164 is
  port(a : in std_logic; o : out std_logic); -- illegal: std_logic_1164 is not used
end;
architecture rtl of numeric_std_without_1164 is
begin
  o <= a;
end;
