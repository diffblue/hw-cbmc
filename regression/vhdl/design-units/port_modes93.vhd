-- IEEE 1076-1993 4.3.2: a port of mode out may be updated but not read.
-- The target of an assignment is not a read (but its index is), and
-- neither is the prefix of a type attribute such as 'length. Ports of
-- mode buffer and inout may be read. (IEEE 1076-2008 6.5.2 also allows
-- reading a port of mode out.)
entity port_modes93 is
  port(a : in bit; i : in natural range 0 to 3;
       y : out bit; v : out bit_vector(3 downto 0);
       b : buffer bit; io : inout bit);
end;
architecture rtl of port_modes93 is
  signal s : bit;
begin
  y <= a;
  process(a, i)
  begin
    v <= (others => '0');
    v(i) <= a; -- the index i is read, the target v is not
  end process;
  b <= a;
  io <= b;
  s <= io;
  p1: assert v'length = 4 and v'left = 3; -- attributes of the type
  p2: assert s = a;
end;
