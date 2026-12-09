-- IEEE 1164: X01 is std_ulogic range 'X' to '1'; 'Z' is not a value
-- of the subtype
library ieee;
use ieee.std_logic_1164.all;
entity std_logic_subtype_value is
end;
architecture rtl of std_logic_subtype_value is
  signal s : X01 := 'Z';
begin
end;
