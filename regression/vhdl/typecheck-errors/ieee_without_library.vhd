-- IEEE 1076-2008 13.2: only the libraries STD and WORK are implicitly
-- visible in every design unit; ieee requires a library clause.
use ieee.std_logic_1164.all; -- illegal: no "library ieee;"
entity ieee_without_library is
  port(a : in std_logic; o : out std_logic);
end;
architecture rtl of ieee_without_library is
begin
  o <= a;
end;
