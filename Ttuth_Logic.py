def NOT(a):
    return not a

def AND(a, b):
    return a and b

def OR(a, b):
    return a or b

def XOR(a, b):
    return a != b

def NAND(a, b):
    return not (a and b)

def NOR(a, b):
    return not (a or b)

def IMPLIES(a, b):
    return (not a) or b

def XNOR(a, b):
    return a == b


PRECEDENCE = {
    '~': 5,
    '^': 4,
    'NAND': 4,
    'v': 3,
    'XOR': 3,
    'NOR': 3,
    '=>': 2,
    '<=>': 1,
    'XNOR': 1
}


class Node:
    def __init__(self, value, left=None, right=None):
        self.value = value
        self.left = left
        self.right = right


def tokenize(expr):
    expr = expr.replace('(', ' ( ').replace(')', ' ) ')
    expr = expr.replace('<=>', ' <=> ').replace('=>', ' => ')
    expr = expr.replace('~', ' ~ ').replace('^', ' ^ ')
    raw_tokens = expr.split()

    word_to_op = {
        'NOT': '~',
        'AND': '^',
        'OR': 'v',
        'XOR': 'XOR',
        'NAND': 'NAND',
        'NOR': 'NOR',
        'XNOR': 'XNOR',
        'IMPLIES': '=>',
        'IFF': '<=>'
    }

    tokens = []
    for t in raw_tokens:
        upper = t.upper()
        if upper in word_to_op:
            tokens.append(word_to_op[upper])
        else:
            tokens.append(t)
    return tokens


def build_tree(expr):
    tokens = tokenize(expr)
    values_stack = []
    ops_stack = []

    def apply_op():
        op = ops_stack.pop()
        if op == '~':
            right = values_stack.pop()
            values_stack.append(Node(op, right=right))
        else:
            right = values_stack.pop()
            left = values_stack.pop()
            values_stack.append(Node(op, left=left, right=right))

    for tok in tokens:
        if tok == '(':
            ops_stack.append(tok)
        elif tok == ')':
            while ops_stack and ops_stack[-1] != '(':
                apply_op()
            ops_stack.pop()
        elif tok in PRECEDENCE:
            while (ops_stack and ops_stack[-1] != '(' and
                   PRECEDENCE[ops_stack[-1]] >= PRECEDENCE[tok] and tok != '~'):
                apply_op()
            ops_stack.append(tok)
        else:
            values_stack.append(Node(tok))

    while ops_stack:
        apply_op()

    return values_stack[0]


def evaluate_postorder(node, row_values):
    if node.left is None and node.right is None:
        return row_values[node.value]

    if node.value == '~':
        return NOT(evaluate_postorder(node.right, row_values))

    left_val = evaluate_postorder(node.left, row_values)
    right_val = evaluate_postorder(node.right, row_values)

    if node.value == '^':
        return AND(left_val, right_val)
    elif node.value == 'v':
        return OR(left_val, right_val)
    elif node.value == 'XOR':
        return XOR(left_val, right_val)
    elif node.value == 'NAND':
        return NAND(left_val, right_val)
    elif node.value == 'NOR':
        return NOR(left_val, right_val)
    elif node.value == '=>':
        return IMPLIES(left_val, right_val)
    elif node.value == '<=>' or node.value == 'XNOR':
        return XNOR(left_val, right_val)


def get_variables(expr):
    tokens = tokenize(expr)
    vars_list = []
    for t in tokens:
        if t not in PRECEDENCE and t not in ('(', ')'):
            if t not in vars_list:
                vars_list.append(t)
    vars_list.sort()
    return vars_list


def print_truth_table(expr):
    tree = build_tree(expr)
    variables = get_variables(expr)
    n = len(variables)
    total_rows = 2 ** n

    header = " | ".join(variables) + " || " + expr
    print("\n" + header)
    print("-" * len(header))

    results = []

    for i in range(total_rows):
        bits = bin(i)[2:].zfill(n)
        row_values = {}
        row_str = []

        for j in range(n):
            val = (bits[j] == '1')
            row_values[variables[j]] = val
            row_str.append(bits[j])

        res = int(evaluate_postorder(tree, row_values))
        results.append(res)

        centered_res = str(res).center(len(expr))
        print(" | ".join(row_str) + " || " + centered_res)

    if all(results):
        print("\nType: TAUTOLOGY (Always 1)")
    elif not any(results):
        print("\nType: CONTRADICTION (Always 0)")
    else:
        print("\nType: CONTINGENCY (Mixed 0 and 1)")


def verify_equivalence(expr1, expr2):
    tree1 = build_tree(expr1)
    tree2 = build_tree(expr2)

    vars1 = get_variables(expr1)
    vars2 = get_variables(expr2)
    variables = sorted(list(set(vars1 + vars2)))
    n = len(variables)
    total_rows = 2 ** n

    header = " | ".join(variables) + f" || {expr1} | {expr2} | Match"
    print("\n" + header)
    print("-" * len(header))

    equivalent = True
    for i in range(total_rows):
        bits = bin(i)[2:].zfill(n)
        row_values = {}
        row_str = []

        for j in range(n):
            row_values[variables[j]] = (bits[j] == '1')
            row_str.append(bits[j])

        r1 = int(evaluate_postorder(tree1, row_values))
        r2 = int(evaluate_postorder(tree2, row_values))
        match = "OK" if r1 == r2 else "NO"
        if r1 != r2:
            equivalent = False

        c1 = str(r1).center(len(expr1))
        c2 = str(r2).center(len(expr2))
        cm = match.center(5)
        print(" | ".join(row_str) + f" || {c1} | {c2} | {cm}")

    if equivalent:
        print("\nResult: LOGICALLY EQUIVALENT (P ≡ Q)")
    else:
        print("\nResult: NOT LOGICALLY EQUIVALENT")


print("1. Generate Truth Table")
print("2. Verify Logical Equivalence")
choice = input("Choose (1 or 2 Expression): ")

if choice == "1":
    expr = input("Enter expression: ")
    print_truth_table(expr)
elif choice == "2":
    e1 = input("Enter First Expression : ")
    e2 = input("Enter Second Expression : ")
    verify_equivalence(e1, e2)