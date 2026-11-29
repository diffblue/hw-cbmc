-- IEEE 1076-2008 9.2.3: the matching ordering operators ?< ?<= ?> ?>=
-- are defined on bit and std_ulogic only, not on their vectors
library ieee;
use ieee.std_logic_1164.all;
entity matching_ordering_vector is
  port(a, b : in std_logic_vector(3 downto 0); y : out std_logic);
end;
architecture rtl of matching_ordering_vector is
begin
  y <= a ?< b;
end;
