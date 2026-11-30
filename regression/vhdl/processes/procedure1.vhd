-- IEEE 1076-2008 4.2: a procedure declared in an architecture, called
-- from a process
entity procedure1 is
  port(a : in bit_vector(3 downto 0); y : out bit);
end;
architecture rtl of procedure1 is
  procedure parity(v : in bit_vector(3 downto 0); p : out bit) is
    variable r : bit := '0';
  begin
    for i in v'range loop
      r := r xor v(i);
    end loop;
    p := r;
  end procedure;
begin
  process(a)
    variable p : bit;
  begin
    parity(a, p);
    y <= p;
  end process;
  p1: assert y = (a(0) xor a(1) xor a(2) xor a(3));
end;
