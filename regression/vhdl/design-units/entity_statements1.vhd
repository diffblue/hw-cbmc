-- IEEE 1076-2008 3.2.3, 3.2.4: an entity declaration has a declarative
-- part and a statement part. The statements are passive: concurrent
-- assertions and passive processes, which do not assign signals.
-- IEEE 1076-2008 12.1: the architecture is a declarative region nested
-- in that of the entity, so the entity's declarations are visible in
-- the architecture.
entity entity_statements1 is
  port(a : in bit; o : out bit);
  signal s : bit := '0'; -- a signal in the entity declarative part
begin
  -- a passive process: it reads a and s, and assigns a variable
  checker: process(a, s)
    variable both : bit;
  begin
    both := a and s;
    p0: assert both = '0' or a = '1';
  end process;

  p1: assert s = '0' or s = '1';
end;

architecture rtl of entity_statements1 is
  signal t : bit;
begin
  s <= a;
  t <= not a;
  o <= t;
  p2: assert t = not a;
end;
